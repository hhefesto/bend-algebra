{
  description = "bend-algebra: Agda's commutative rings, vectors, orders and matrices (Spectra2's Scalar and Matrix) in Bend, every law kernel-checked";

  inputs = {
    # the pinned Bend (2.0.39, with BendTT for --verdict), as mugen-app's
    bend-frp.url = "github:hhefesto/bend-frp";
    nixpkgs.follows = "bend-frp/nixpkgs";
  };

  outputs = inputs@{ self, nixpkgs, bend-frp, ... }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      lib = pkgs.lib;
      bend = bend-frp.packages.${system}.bend;
      modules = [ "Ring" "Vec" "Order" "Matrix" "Block" "Semiring" "Solver" ];
      # what the hub's package holds beside hub/Package.bend and the LICENSE
      hubFiles = modules;
      # run `script` in a writable copy of the source
      inSource = name: tools: script:
        pkgs.runCommand "bend-algebra-${name}" { nativeBuildInputs = [ bend ] ++ tools; } ''
          export HOME=$TMPDIR BEND_NO_TELEMETRY=1
          mkdir w
          cp -r ${self} w/bend-algebra
          chmod -R u+w w
          cd w/bend-algebra
          ${script}
          touch $out
        '';
      # one module under the kernel: a check of its own, so that Nix runs
      # them at once, one per core
      verdict = m: inSource "verdict-${m}" [ ] ''
        bend ${m}.bend --verdict 2>&1 | tee v.log
        grep -qx 'ALL PROOFS CHECK' v.log
      '';
    in {
      packages.${system} = {
        # the source, to put beside a Bend program as bend-algebra/
        default = pkgs.runCommand "bend-algebra" { } ''
          cp -r ${self} $out
          chmod u+w $out
          rm -f $out/flake.nix $out/flake.lock
        '';
        # the package for the Bend hub, as `bend Package.bend --publish
        # hhefesto-algebra@VERSION` takes it: hub/Package.bend (it imports
        # every module) beside the modules and the LICENSE
        hub = pkgs.runCommand "bend-algebra-hub" { } ''
          mkdir $out
          cp ${self}/hub/Package.bend ${self}/LICENSE $out/
          cp ${lib.concatMapStringsSep " " (f: "${self}/${f}.bend") hubFiles} $out/
        '';
      };

      checks.${system} = lib.listToAttrs (map (m: lib.nameValuePair "verdict-${m}" (verdict m)) modules) // {
        # the hub's package checks as it will be published, alone (an empty
        # BEND_LIB): its entry and all it imports, under --verdict; and it
        # holds those files and no others
        hub = pkgs.runCommand "bend-algebra-hub-check" { nativeBuildInputs = [ bend ]; } ''
          export HOME=$TMPDIR BEND_NO_TELEMETRY=1 BEND_LIB=$TMPDIR/lib
          mkdir $BEND_LIB
          cp -r ${self.packages.${system}.hub} w
          chmod -R u+w w
          cd w
          bend Package.bend --verdict 2>&1 | tee ../log
          grep -qx 'ALL PROOFS CHECK' ../log
          find . -type f | sort | tee ../files
          test "$(wc -l < ../files)" = ${toString (2 + builtins.length hubFiles)}
          cp ../log $out
        '';
        # each mistake in probe/mutants/ refused by the kernel
        mutants = inSource "mutants" [ pkgs.bash pkgs.patch ] ''
          bash ./mutants.sh
        '';
      };
    };
}
