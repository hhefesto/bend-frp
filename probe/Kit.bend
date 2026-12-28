import Base
import ../Web.bend as W
import ../Kit.bend as K

# Kit.bend's widgets, rendered to HTML (W.render), and its texts kept by
# name, its cookies and its tags read, against what was worked out by hand;
# and a long cookie text and a long list read in JavaScript on a small stack
# (`long`).

type T is Data:
  T{+name: String, +ok: Bool}

def eqs(+name: String, +got: String, +want: String) -> T:
  T{name ++ ": " ++ got, String.eq(got, want)}

def html(+h: W.Html) -> String:
  W.render(h)

def eff.show(e: W.Effect) -> String:
  match e:
    case W.Navigate{u}:
      "nav " ++ u
    case W.ScrollTo{y, s}:
      "top"
    case W.ScrollInto{q, b}:
      "into " ++ q ++ " " ++ b
    case other:
      "?"

def effs.show(es: List<&2, W.Effect>) -> String:
  match es:
    case Nil{}:
      ""
    case Con{e, t}:
      eff.show(e) ++ ";" ++ effs.show(t)

def may(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      "none"
    case Some{s}:
      "some " ++ s

def kvs() -> List<&2, K.kit.Kv>:
  K.kit.set(K.kit.set(K.kit.set([], "a", "1"), "b", "two"), "a", "3")

def views() -> List<&2, T>:
  [ eqs("elc", html(K.kit.elc("div", "x y", [K.kit.t("a<b")])), "<div class=\"x y\">a&lt;b</div>")
  , eqs("link", html(K.kit.link([K.kit.cls("nav-link")], "/wiki/A%20B", [K.kit.t("W")])), "<a class=\"nav-link\" href=\"/wiki/A%20B\">W</a>")
  , eqs("button", html(K.kit.button([K.kit.cls("btn")], "send", [K.kit.t("Send")])), "<button class=\"btn\" type=\"button\">Send</button>")
  , eqs("input", html(K.kit.input([K.kit.id("q")], "q", "hi \"x\"")), "<input id=\"q\" value=\"hi &quot;x&quot;\">")
  , eqs("check on", html(K.kit.check([], "c", True{})), "<input type=\"checkbox\" checked>")
  , eqs("srcset", K.kit.srcset("img/a", "webp", [480, 952]), "img/a-480.webp 480w, img/a-952.webp 952w")
  , eqs("img lazy", html(K.kit.img("img/a", "webp", 952, 510, [480, 952], "100vw", "Un \"torno\"", False{}, [K.kit.cls("c")])), "<img class=\"c\" loading=\"lazy\" decoding=\"async\" sizes=\"100vw\" srcset=\"img/a-480.webp 480w, img/a-952.webp 952w\" width=\"952\" height=\"510\" alt=\"Un &quot;torno&quot;\" src=\"img/a-952.webp\">")
  , eqs("img eager", html(K.kit.img("b", "jpg", 640, 480, [640], "50vw", "", True{}, [])), "<img fetchpriority=\"high\" decoding=\"async\" sizes=\"50vw\" srcset=\"b-640.jpg 640w\" width=\"640\" height=\"480\" alt=\"\" src=\"b-640.jpg\">")
  , eqs("check off", html(K.kit.check([], "c", False{})), "<input type=\"checkbox\">")
  , eqs("select", html(K.kit.select([], "s", [K.kit.Opt{"a", "A"}, K.kit.Opt{"b", "B"}], "b")), "<select value=\"b\"><option value=\"a\">A</option><option value=\"b\" selected>B</option></select>")
  , eqs("void", html(K.kit.void("img", [K.kit.at("src", "/x.png")])), "<img src=\"/x.png\">")
  , eqs("raw", html(K.kit.raw("div", [], "<b>x</b>")), "<div><b>x</b></div>")
  , eqs("cats", html(K.kit.el("p", K.kit.cats([[K.kit.t("a")], [], [K.kit.t("b"), K.kit.t("c")]]))), "<p>abc</p>")
  , eqs("when", html(K.kit.el("p", K.kit.when(False{}, [K.kit.t("a")]))), "<p></p>")
  , eqs("at.if", html(K.kit.ela("p", K.kit.at.if(True{}, "hidden", ""), [])), "<p hidden=\"\"></p>")
  ]

def others() -> List<&2, T>:
  [ eqs("go", effs.show(K.kit.go("/forum")), "nav /forum;top;")
  , eqs("go #", effs.show(K.kit.go("/manual#install")), "nav /manual#install;")
  , eqs("get", K.kit.get(kvs(), "a"), "3")
  , eqs("get b", K.kit.get(kvs(), "b"), "two")
  , eqs("get none", K.kit.get(kvs(), "z"), "")
  , eqs("has", K.kit.bit(K.kit.has(kvs(), "b")), "1")
  , eqs("has not", K.kit.bit(K.kit.has(kvs(), "z")), "")
  , eqs("del", K.kit.bit(K.kit.has(K.kit.del(kvs(), "a"), "a")), "")
  , eqs("flip", K.kit.bit(K.kit.on(K.kit.flip([], "f"), "f")), "1")
  , eqs("flip twice", K.kit.bit(K.kit.on(K.kit.flip(K.kit.flip([], "f"), "f"), "f")), "")
  , eqs("tag.is", K.kit.bit(K.kit.tag.is("in:email", "in:")), "1")
  , eqs("tag.arg", K.kit.tag.arg("in:email", "in:"), "email")
  , eqs("cookie", may(K.kit.cookie("a=1; XSRF-TOKEN=ab=c; b=2", "XSRF-TOKEN")), "some ab=c")
  , eqs("cookie first", may(K.kit.cookie("x=1;x=2", "x")), "some 1")
  , eqs("cookie prefix", may(K.kit.cookie("XSRF-TOKENX=1", "XSRF-TOKEN")), "none")
  , eqs("cookie none", may(K.kit.cookie("", "a")), "none")
  , eqs("cookie empty", may(K.kit.cookie("a=", "a")), "some ")
  , eqs("trim", K.kit.trim("  a b  "), "a b")
  , eqs("sel.id", K.kit.sel.id("post_12"), "[id=\"post_12\"]")
  , eqs("sel.id odd", K.kit.sel.id("a\"b\\c d?"), "[id=\"a\\\"b\\\\c d?\"]")
  , eqs("frag", effs.show(K.kit.frag("")), "")
  , eqs("frag some", effs.show(K.kit.frag("Intro-1")), "into [id=\"Intro-1\"] start;")
  ]

def count(ts: List<&2, T>, +ok: Nat, +all: Nat, +fails: String) -> String:
  match ts:
    case Nil{}:
      fails ++ "PASS: " ++ Nat.show(ok) ++ " / " ++ Nat.show(all)
    case Con{T{+n, +o}, t}:
      count(t, Bool.pick(Nat, o, Nat.add(ok, 1n), ok), Nat.add(all, 1n), Bool.pick(String, o, fails, fails ++ "FAIL: " ++ n ++ "\n"))

def report() -> String:
  count(K.kit.cat(T, views(), others()), 0n, 0n, "")

# a cookie text of n pieces "k<i>=v", the last "want=yes"
def ck.many(n: Nat, acc: String) -> String:
  match n:
    case Zero{}:
      acc ++ "want=yes"
    case Succ{m}:
      ck.many(m, acc ++ "k=v; ")

def kv.many(n: Nat, acc: List<&2, K.kit.Kv>) -> List<&2, K.kit.Kv>:
  match n:
    case Zero{}:
      K.kit.Kv{"last", "yes"} <> acc
    case Succ{m}:
      kv.many(m, K.kit.Kv{"k", "v"} <> acc)

def long(+n: Nat) -> String:
  "long " ++ may(K.kit.cookie(ck.many(n, ""), "want")) ++ " " ++ K.kit.get(K.kit.del(kv.many(n, []), "k"), "last")

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(report())
