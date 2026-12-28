{
  description = "bend-frp: functional reactive programming in Bend, after Conal Elliott";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  # Bend 2.0.39, the one horas (bend-frp's other user) and ana build with
  inputs.bend2 = {
    url = "github:bendlang/bend/0ba4e5ec0d3c9e93d653883b9184488468040001";
    inputs.nixpkgs.follows = "nixpkgs";
  };

  outputs =
    { self, nixpkgs, bend2 }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
      ];
      each = f: nixpkgs.lib.genAttrs systems (system: f system nixpkgs.legacyPackages.${system});
      # What a build sees: the library, its proofs, its pages
      src = nixpkgs.lib.fileset.toSource {
        root = ./.;
        fileset = nixpkgs.lib.fileset.unions [
          ./Frp.bend
          ./Dyn.bend
          ./Ops.bend
          ./LAWS.bend
          ./PROPOSED.bend
          ./PROOF.bend
          ./proof
          ./Web.bend
          ./Kit.bend
          ./Record.bend
          ./Desk.bend
          ./runtime.js
          ./probe
          ./examples
          ./hub
          ./LICENSE
        ];
      };
      # the package for the Bend hub, as `bend Package.bend --publish
      # hhefesto-frp@VERSION` takes it: hub/Package.bend (it imports every
      # module) beside the library, its laws and proofs, and the LICENSE
      hubFor =
        pkgs:
        pkgs.runCommand "bend-frp-hub" { } ''
          mkdir -p $out/proof
          cp ${src}/hub/Package.bend ${src}/LICENSE $out/
          cp ${src}/{Frp,Dyn,Ops,Web,Kit,Record,Desk,LAWS,PROPOSED,PROOF}.bend $out/
          cp ${src}/proof/*.bend $out/proof/
        '';
      # Lean v4.34.0, the release `bend --verdict` builds its kernel with
      leanFor = pkgs: pkgs.callPackage ./nix/lean4.nix { };
      # BendTT, the kernel `bend --verdict` checks a book with: the
      # bendtt.lean of the pinned Bend, built as bend2/safe.ts kernel_bin
      # does (lean -c, then leanc -O3 -DNDEBUG), once, in the store.  bend
      # takes it from $BENDTT and builds nothing in ~/.bend.  (ana's, as is.)
      bendttFor =
        pkgs:
        pkgs.runCommandCC "bendtt" { nativeBuildInputs = [ (leanFor pkgs) ]; } ''
          export HOME=$TMPDIR LEAN_CC=${pkgs.stdenv.cc}/bin/cc
          cp ${bend2.packages.${pkgs.stdenv.hostPlatform.system}.default}/libexec/bend/bend2/bendtt.lean .
          lean -c bendtt.c bendtt.lean
          leanc -O3 -DNDEBUG bendtt.c -o bendtt
          install -Dm755 bendtt $out/bin/bendtt
        '';
      # the pinned bend, telemetry off, with the kernel: `bend FILE --verdict` works
      bendFor =
        pkgs:
        pkgs.writeShellScriptBin "bend" ''
          export BEND_NO_TELEMETRY=1
          export BENDTT="''${BENDTT:-${bendttFor pkgs}/bin/bendtt}"
          exec ${bend2.packages.${pkgs.stdenv.hostPlatform.system}.default}/bin/bend "$@"
        '';
      # run `script` in a writable copy of the source, with bend on PATH
      inSource =
        pkgs: name: script:
        pkgs.runCommand "bend-frp-${name}" { nativeBuildInputs = [ (bendFor pkgs) ]; } ''
          export HOME=$TMPDIR
          cp -r ${src} w
          chmod -R u+w w
          cd w
          ${script}
        '';
      # a page, bundled: the page and its JavaScript, a plain web directory
      # (what Capacitor takes as its webDir)
      pageFor =
        pkgs: name: dir:
        inSource pkgs name ''
          bend ${dir}/page.html -o $out
        '';
    in
    {
      packages = each (
        system: pkgs: {
          default = bendFor pkgs;
          bend = bendFor pkgs;
          lean4 = leanFor pkgs;
          bendtt = bendttFor pkgs;
          hub = hubFor pkgs;
          todo = pageFor pkgs "todo" "examples/todo";
          probe = pageFor pkgs "probe" "probe";
          # the browser layer's page (probe/browser.sh drives it in WebKit)
          browser = inSource pkgs "browser" ''
            bend probe/browser.html -o $out
            bend probe/fetch.html -o $out/fetch
            bend probe/svg.html -o $out/svg
          '';
        }
      );

      checks = each (
        system: pkgs: {
          # the laws hold: Bend's checker, then BendTT's kernel
          proofs = inSource pkgs "proofs" ''
            bend PROOF.bend --verdict 2>&1 | tee $out
            grep -q 'ALL PROOFS CHECK' $out
          '';
          # every module and example checks
          modules = inSource pkgs "modules" ''
            for f in Frp.bend Dyn.bend Ops.bend Web.bend Kit.bend Record.bend Desk.bend probe/Record.bend probe/Kit.bend probe/Desk.bend probe/Probe.bend probe/Probe2.bend probe/Snap.bend probe/Switch.bend probe/Time.bend probe/Dyn.bend probe/Ops.bend probe/Page.bend probe/Browser.bend probe/Fetch.bend probe/Svg.bend examples/todo/App.bend; do
              echo "== $f"
              bend $f --check-only 2>&1 | tee log
              grep -q 'ALL PROOFS CHECK' log
              cat log >> $out
            done
          '';
          # snap runs as its meaning says, on a sample input
          snap = inSource pkgs "snap" ''
            bend probe/Snap.bend 2>&1 | tee $out
            grep -qxF "[[10, 25, 37], [10, 25, 37], [1]]" $out
          '';
          # switch runs as its meaning says, on a sample input
          switch = inSource pkgs "switch" ''
            bend probe/Switch.bend 2>&1 | tee $out
            grep -qxF "[[1, 2, 10, 19, 1, 2], [1, 2, 10, 19, 1, 2]]" $out
          '';
          # Time's arithmetic and conversions, run, against values worked out by hand
          time = inSource pkgs "time" ''
            bend probe/Time.bend 2>&1 | tee $out
            grep -qxF "1+2147483648 0+4290672328 8+536870912 2+1073741824 2+4294967196 1+1007169830 2.5 2+3221225472 0+0 0+1073741824 0+4294967294" $out
          '';
          # zip and join run as their meanings say, on sample Dyns
          dyn = inSource pkgs "dyn" ''
            bend probe/Dyn.bend 2>&1 | tee $out
            grep -qxF "[[0, 100, 102, 304, 304, 504, 504, 504], [0, 100, 102, 304, 304, 504, 504, 504], [0, 1, 101, 103, 103, 200, 200, 207], [0, 1, 101, 103, 103, 200, 200, 207]]" $out
          '';
          # Ops.bend's combinators run as their meanings say, on sample events
          ops = inSource pkgs "ops" ''
            bend probe/Ops.bend 2>&1 | tee $out
            grep -qxF '[" 2:1 4:22 6:30 8:4", " 2:1 4:2 6:30 8:4", " 2:1 8:4", " 2:1 4:2", " 2:1 4:2 | 8:4", " 2:1 6:3", " 4:1 6:2 10:4", " 7:2 14:4 21:5", " 2:1 10:3 18:5"]' $out
          '';
          # a view rendered to HTML, and addresses split, as worked out by hand
          page = inSource pkgs "page" ''
            bend probe/Page.bend 2>&1 | tee $out
            grep -qxF '["<div class=\"app\">a &lt; b &amp; &quot;c&quot;<input value=\"q&quot;x\" checked><p><b>raw</b></p></div>", "notes|7", "a|b"]' $out
          '';
          # Record.bend writes a record's source as worked out by hand
          record = inSource pkgs "record" ''
            bend probe/Record.bend 2>&1 | tee $out
            grep -qxF '"import Base\n\n# Written by StateGen.bend (bend-frp'"'"'s Record.bend): a getter and a setter for each field.\n\ntype B is Data:\n  B{+on: Bool, +n: U32}\n\ndef b.init() -> B:\n  B{False{}, 7}\n\ndef b.on(+s: B) -> Bool:\n  match s:\n    case B{v, f1}:\n      v\n\ndef b.on.to(+s: B, +v: Bool) -> B:\n  match s:\n    case B{old, f1}:\n      B{v, f1}\n\ndef b.n(+s: B) -> U32:\n  match s:\n    case B{f0, v}:\n      v\n\ndef b.n.to(+s: B, +v: U32) -> B:\n  match s:\n    case B{f0, old}:\n      B{f0, v}"' $out
          '';
          # Kit.bend's widgets and helpers against worked values
          # (probe/Kit.bend), natively and as JavaScript on a 256 KB stack
          # (an iPhone's is small), with a 50000-piece cookie text and list
          kit = inSource pkgs "kit" ''
            bend probe/Kit.bend | tee kit.log
            grep -qx 'PASS: \([0-9]*\) / \1' kit.log
            bend probe/Kit.bend -o kit.mjs > /dev/null
            js=$(${pkgs.nodejs}/bin/node --stack-size=256 -e 'import(process.argv[1]).then((m) => console.log(m.default.report(), m.default.long(50000)))' "$PWD/kit.mjs")
            echo "$js" | tee $out
            [ "$js" = "$(cat kit.log) long some yes yes" ]
          '';
          # Desk.bend (a desk of windows: drag, snap, stack, save) against
          # AAnalyzer.Desk's hspec suite: its worked cases and its properties,
          # 16 x 256 generated cases, split in halves so they run on every core
          desk = inSource pkgs "desk" ''
            bend probe/Desk.bend 2>&1 | tee $out
            grep -qx 'PASS: \([0-9]*\) / \1' $out
          '';
          # the laws catch each mistake in probe/mutants/: PROOF.bend fails on every one
          mutants = inSource pkgs "mutants" ''
            bash probe/mutants.sh > $out 2>&1 || { cat $out; exit 1; }
            cat $out
          '';
          # the hub's package checks as it will be published, alone (an
          # empty BEND_LIB): its entry and all it imports, the proofs among
          # them, under --verdict; and it holds those files and no others
          hub = pkgs.runCommand "bend-frp-hub-check" { nativeBuildInputs = [ (bendFor pkgs) ]; } ''
            export HOME=$TMPDIR BEND_LIB=$TMPDIR/lib
            mkdir $BEND_LIB
            cp -r ${hubFor pkgs} w
            chmod -R u+w w
            cd w
            bend Package.bend --verdict 2>&1 | tee ../log
            grep -qx 'ALL PROOFS CHECK' ../log
            find . -type f | sort | tee ../files
            test "$(wc -l < ../files)" = 18
            cp ../log $out
          '';
          inherit (self.packages.${system}) todo probe browser;
        }
      );

      devShells = each (
        system: pkgs: {
          default = pkgs.mkShell {
            packages = [
              (bendFor pkgs)
              (leanFor pkgs)
              pkgs.nodejs
            ];
          };
        }
      );
    };
}
