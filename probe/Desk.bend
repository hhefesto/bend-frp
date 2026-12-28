import Base
import ../Desk.bend as D

# Desk.bend against AAnalyzer.Desk's hspec suite (test/DeskSpec.hs,
# 698c6df1): its worked cases one by one, and its properties over generated
# desks (the same generators' ranges; a fixed seed). Each property runs on
# 256 cases, split in halves down to one case per call, so the cases run on
# every core. Prints the failures, then "PASS: n / n".

type T is Data:
  T{+name: String, +ok: Bool}

def r(+x: F32, +y: F32, +w: F32, +h: F32) -> D.desk.Rect:
  D.desk.Rect{x, y, w, h}

def rect.show(+v: D.desk.Rect) -> String:
  D.desk.Rect{+x, +y, +w, +h} = v
  F32.show(x) ++ " " ++ F32.show(y) ++ " " ++ F32.show(w) ++ " " ++ F32.show(h)

def mrect.show(m: Maybe<&2, D.desk.Rect>) -> String:
  match m:
    case None{}:
      "none"
    case Some{+v}:
      rect.show(v)

def carry.show(m: Maybe<&2, D.desk.Carry>) -> String:
  match m:
    case None{}:
      "free"
    case Some{D.desk.Carry{+i, +g, +fx, +fy, +ax, +ay, +a}}:
      "held " ++ i

# a desk as text: its windows, stack, carry and size
def desk.show(+d: D.desk.Desk) -> String:
  D.desk.Desk{_, +c, +dw, +dh} = d
  D.desk.save(d) ++ " " ++ carry.show(c) ++ " " ++ F32.show(dw) ++ "x" ++ F32.show(dh)

def eqs(+name: String, +got: String, +want: String) -> T:
  T{name ++ ": " ++ got ++ " (want " ++ want ++ ")", String.eq(got, want)}

def spec.a() -> D.desk.Spec:
  D.desk.Spec{"panel", "Panel", r(10.0, 0.0, 560.0, 640.0), 240.0, 120.0, True{}, True{}}

def spec.b() -> D.desk.Spec:
  D.desk.Spec{"plot", "Data and Fits Plot", r(300.0, 0.0, 876.0, 654.0), 420.0, 320.0, True{}, True{}}

def specs2() -> List<&2, D.desk.Spec>:
  [spec.a(), spec.b()]

def specs.fixed() -> List<&2, D.desk.Spec>:
  [D.desk.Spec{"panel", "Panel", r(10.0, 0.0, 560.0, 640.0), 240.0, 120.0, False{}, True{}}, spec.b()]

def desk2() -> D.desk.Desk:
  D.desk.factory(specs2(), 1440.0, 760.0)

def rect.of.m(m: Maybe<&2, D.desk.Win>) -> Maybe<&2, D.desk.Rect>:
  match m:
    case None{}:
      None{}
    case Some{D.desk.Win{_, +v, _}}:
      Some{v}

def rect.of(+id: String, +d: D.desk.Desk) -> String:
  mrect.show(rect.of.m(D.desk.find(id, d)))

def place.show(m: Maybe<&2, D.desk.Place>) -> String:
  match m:
    case None{}:
      "none"
    case Some{D.desk.Place{+v, +z, +o, +h}}:
      rect.show(v) ++ " z" ++ U32.show(z) ++ " " ++ Bool.show(o) ++ " " ++ Bool.show(h)

def neg(+v: F32) -> F32:
  (0.0 - v : F32)

# field readers (a local value cannot be destructured after a let)
def r.x(+v: D.desk.Rect) -> F32:
  D.desk.Rect{+x, _, _, _} = v
  x

def r.y(+v: D.desk.Rect) -> F32:
  D.desk.Rect{_, +y, _, _} = v
  y

def r.w(+v: D.desk.Rect) -> F32:
  D.desk.Rect{_, _, +w, _} = v
  w

def r.h(+v: D.desk.Rect) -> F32:
  D.desk.Rect{_, _, _, +h} = v
  h

def k.dw(+d: D.desk.Desk) -> F32:
  D.desk.Desk{_, _, +dw, _} = d
  dw

def k.dh(+d: D.desk.Desk) -> F32:
  D.desk.Desk{_, _, _, +dh} = d
  dh

def k.wins(+d: D.desk.Desk) -> List<&2, D.desk.Win>:
  D.desk.Desk{+ws, _, _, _} = d
  ws

def k.carry(+d: D.desk.Desk) -> Maybe<&2, D.desk.Carry>:
  D.desk.Desk{_, +c, _, _} = d
  c

def b.desk(+b: D.desk.Both) -> D.desk.Desk:
  D.desk.Both{+d, _} = b
  d

def b.chosen(+b: D.desk.Both) -> List<&2, D.desk.Pick>:
  D.desk.Both{_, +c} = b
  c

def s.mw(+x: D.desk.Spec) -> F32:
  D.desk.Spec{_, _, _, +mw, _, _, _} = x
  mw

def s.mh(+x: D.desk.Spec) -> F32:
  D.desk.Spec{_, _, _, _, +mh, _, _} = x
  mh

def front.go(ws: List<&2, D.desk.Win>, +last: String) -> String:
  match ws:
    case Nil{}:
      last
    case Con{D.desk.Win{+i, _, _}, +t}:
      front.go(t, i)

def front(+d: D.desk.Desk) -> String:
  D.desk.Desk{+ws, _, _, _} = d
  front.go(ws, "")

def restored.show(x: D.desk.Restored) -> String:
  match x:
    case D.desk.FromFactory{}:
      "factory"
    case D.desk.Unfit{}:
      "unfit"
    case D.desk.FromSaved{+d}:
      "saved " ++ desk.show(d)

def worked() -> List<&2, T>:
  +sa = spec.a()
  +sp = specs2()
  +d2 = desk2()
  +held = D.desk.step(False{}, sp, D.desk.Press{"plot", D.desk.ByTitle{}, 400.0, 10.0}, d2)
  +shut = D.desk.step(False{}, sp, D.desk.Close{"panel"}, d2)
  +carried = D.desk.steps(True{}, sp, [D.desk.Press{"panel", D.desk.ByTitle{}, 100.0, 10.0}, D.desk.Point{95.0, 40.0, False{}}], d2)
  +fixed = specs.fixed()
  +byc = D.desk.step(False{}, fixed, D.desk.Press{"panel", D.desk.ByCorner{}, 300.0, 300.0}, d2)
  +narrow = D.desk.step(False{}, sp, D.desk.Resized{800.0, 600.0}, d2)
  +back = D.desk.step(False{}, sp, D.desk.Resized{1200.0, 760.0}, narrow)
  +small = D.desk.step.chosen(False{}, sp, D.desk.Resized{1440.0, 500.0}, D.desk.Both{d2, D.desk.chosen.of(d2)})
  +big = D.desk.step.chosen(False{}, sp, D.desk.Resized{1440.0, 760.0}, small)
  [ eqs("magnetOn on no-alt", Bool.show(D.desk.magnet.on(True{}, False{})), "True")
  , eqs("magnetOn on alt", Bool.show(D.desk.magnet.on(True{}, True{})), "False")
  , eqs("magnetOn off alt", Bool.show(D.desk.magnet.on(False{}, True{})), "True")
  , eqs("magnetOn off no-alt", Bool.show(D.desk.magnet.on(False{}, False{})), "False")
  , eqs("snap pulls within reach", rect.show(D.desk.snap(D.desk.ByTitle{}, 8.0, 1440.0, 900.0, [], r(5.0, 300.0, 400.0, 300.0))), "0 300 400 300")
  , eqs("snap leaves out of reach", rect.show(D.desk.snap(D.desk.ByTitle{}, 8.0, 1440.0, 900.0, [], r(9.0, 300.0, 400.0, 300.0))), "9 300 400 300")
  , eqs("snap onto another", rect.show(D.desk.snap(D.desk.ByTitle{}, 8.0, 1440.0, 900.0, [r(500.0, 100.0, 300.0, 300.0)], r(806.0, 104.0, 200.0, 200.0))), "800 100 200 200")
  , eqs("snap far edges", rect.show(D.desk.snap(D.desk.ByTitle{}, 8.0, 1440.0, 900.0, [], r(1035.0, 600.0, 400.0, 297.0))), "1040 603 400 297")
  , eqs("snap by corner", rect.show(D.desk.snap(D.desk.ByCorner{}, 8.0, 1440.0, 900.0, [r(700.0, 0.0, 300.0, 300.0)], r(3.0, 3.0, 692.0, 290.0))), "3 3 697 297")
  , eqs("reachable inside", rect.show(D.desk.reachable(1440.0, 900.0, r(300.0, 0.0, 876.0, 654.0))), "300 0 876 654")
  , eqs("move by title", rect.of("plot", D.desk.steps(False{}, sp, [D.desk.Press{"plot", D.desk.ByTitle{}, 400.0, 200.0}, D.desk.Point{450.0, 240.0, False{}}, D.desk.Release{}], d2)), "350 40 876 654")
  , eqs("magnet to left edge", rect.of("panel", D.desk.steps(True{}, sp, [D.desk.Press{"panel", D.desk.ByTitle{}, 100.0, 10.0}, D.desk.Point{95.0, 40.0, False{}}, D.desk.Release{}], d2)), "0 30 560 640")
  , eqs("alt lets go of the magnet", rect.of("panel", D.desk.steps(True{}, sp, [D.desk.Press{"panel", D.desk.ByTitle{}, 100.0, 10.0}, D.desk.Point{95.0, 40.0, True{}}, D.desk.Release{}], d2)), "5 30 560 640")
  , eqs("press while held", desk.show(D.desk.step(False{}, sp, D.desk.Press{"panel", D.desk.ByTitle{}, 20.0, 10.0}, held)), desk.show(held))
  , eqs("press a closed one", desk.show(D.desk.step(False{}, sp, D.desk.Press{"panel", D.desk.ByTitle{}, 20.0, 10.0}, shut)), desk.show(shut))
  , eqs("press an unknown one", desk.show(D.desk.step(False{}, sp, D.desk.Press{"nobody", D.desk.ByTitle{}, 20.0, 10.0}, d2)), desk.show(d2))
  , eqs("carried drawn at the pointer", place.show(D.desk.place(sp, carried, "panel")), "5 30 560 640 z11 True True")
  , eqs("the other drawn as it is", place.show(D.desk.place(sp, carried, "plot")), "300 0 876 654 z10 True False")
  , eqs("fixed window by corner: front, not held", carry.show(k.carry(byc)) ++ " " ++ front(byc), "free panel")
  , eqs("click inside a closed one", desk.show(D.desk.step(False{}, sp, D.desk.Raise{"panel"}, shut)), desk.show(shut))
  , eqs("narrow keeps places", desk.show(D.desk.Desk{k.wins(narrow), None{}, 1440.0, 760.0}), desk.show(d2))
  , eqs("back from narrow", rect.of("plot", back), "300 0 876 654")
  , eqs("plot shrunk by a notice", rect.of("plot", b.desk(small)), "300 0 876 500")
  , eqs("plot back to its size", rect.of("plot", b.desk(big)), "300 0 876 654")
  , eqs("its choice is what is kept", rect.of("plot", D.desk.with.chosen(b.chosen(small), b.desk(small))), "300 0 876 654")
  , eqs("factory at a 1440 browser", desk.show(d2), "{\"stack\":[\"panel\",\"plot\"],\"v\":1,\"wins\":{\"panel\":{\"h\":640,\"open\":true,\"w\":560,\"x\":10,\"y\":0},\"plot\":{\"h\":654,\"open\":true,\"w\":876,\"x\":300,\"y\":0}}} free 1440x760")
  , eqs("saved as aeson writes it: stack in order, windows by name", D.desk.save(D.desk.step(False{}, sp, D.desk.Close{"panel"}, D.desk.step(False{}, sp, D.desk.Raise{"panel"}, d2))), "{\"stack\":[\"plot\",\"panel\"],\"v\":1,\"wins\":{\"panel\":{\"h\":640,\"open\":false,\"w\":560,\"x\":10,\"y\":0},\"plot\":{\"h\":654,\"open\":true,\"w\":876,\"x\":300,\"y\":0}}}")
  , eqs("restore: unknown ignored, missing from factory", restored.show(D.desk.restore(sp, 1440.0, 760.0, Some{Some{D.desk.Saved{["zzz", "plot"], [D.desk.Win{"zzz", r(1.0, 2.0, 300.0, 200.0), True{}}, D.desk.Win{"plot", r(40.0, 50.0, 700.0, 500.0), False{}}]}}})), "saved {\"stack\":[\"panel\",\"plot\"],\"v\":1,\"wins\":{\"panel\":{\"h\":640,\"open\":true,\"w\":560,\"x\":10,\"y\":0},\"plot\":{\"h\":500,\"open\":false,\"w\":700,\"x\":40,\"y\":50}}} free 1440x760")
  , eqs("nothing saved", restored.show(D.desk.restore(sp, 1440.0, 760.0, None{})), "factory")
  , eqs("unreadable", restored.show(D.desk.restore(sp, 1440.0, 760.0, Some{None{}})), "unfit")
  , eqs("saved off the desk comes back", restored.show(D.desk.restore(sp, 1440.0, 760.0, Some{Some{D.desk.Saved{["plot"], [D.desk.Win{"plot", r(3000.0, neg(90.0), 876.0, 654.0), True{}}]}}})), "saved {\"stack\":[\"panel\",\"plot\"],\"v\":1,\"wins\":{\"panel\":{\"h\":640,\"open\":true,\"w\":560,\"x\":10,\"y\":0},\"plot\":{\"h\":654,\"open\":true,\"w\":876,\"x\":1360,\"y\":0}}} free 1440x760")
  , eqs("tabs below 1000", Bool.show(D.desk.windows(999.0)) ++ " " ++ Bool.show(D.desk.windows(1000.0)), "False True")
  , eqs("round half to even", F32.show(D.desk.round(2.5)) ++ " " ++ F32.show(D.desk.round(neg(2.5))) ++ " " ++ F32.show(D.desk.round(1.5)) ++ " " ++ F32.show(D.desk.round(0.4)), "2 -2 2 0")
  ]

# ---- generated cases ----

# a number drawn for case seed s, draw k (a hash, so draws are independent)
def mix(+x: U32) -> U32:
  +a = (x .^. (x >> 16n) : U32)
  +b = (a * 2246822507 : U32)
  +c = (b .^. (b >> 13n) : U32)
  +e = (c * 3266489909 : U32)
  (e .^. (e >> 16n) : U32)

def rnd(+s: U32, +k: U32) -> U32:
  mix((mix((s * 2654435761 : U32)) + (k * 40503 : U32) : U32))

# a whole number in lo..hi
def pick(+s: U32, +k: U32, +lo: F32, +span: U32) -> F32:
  (lo + F32.from_nat(U32.to_nat((rnd(s, k) % span : U32))) : F32)

def coin(+s: U32, +k: U32) -> Bool:
  U32.is_eq((rnd(s, k) % 2 : U32), 1)

def gen.size.w(+s: U32, +k: U32) -> F32:
  pick(s, k, 1000.0, 1561)

def gen.size.h(+s: U32, +k: U32) -> F32:
  pick(s, (k + 1 : U32), 600.0, 841)

def gen.rect(+s: U32, +k: U32) -> D.desk.Rect:
  D.desk.Rect{pick(s, k, neg(400.0), 3001), pick(s, (k + 1 : U32), neg(300.0), 1801), pick(s, (k + 2 : U32), 1.0, 1400), pick(s, (k + 3 : U32), 1.0, 1000)}

def gen.rects(n: Nat, +s: U32, +k: U32) -> List<&2, D.desk.Rect>:
  match n:
    case 0n:
      []
    case 1n+p:
      gen.rect(s, k) <> gen.rects(p, s, (k + 4 : U32))

def name.of(+i: U32) -> String:
  match i:
    case 0:
      "panel"
    case 1:
      "plot"
    case 2:
      "data"
    case 3:
      "params"
    case other:
      "results"

def gen.specs.go(n: Nat, +s: U32, +i: U32) -> List<&2, D.desk.Spec>:
  match n:
    case 0n:
      []
    case 1n+p:
      +k = (100 + (i * 10 : U32) : U32)
      D.desk.Spec{name.of(i), name.of(i), gen.rect(s, k), pick(s, (k + 4 : U32), 120.0, 301), pick(s, (k + 5 : U32), 80.0, 241), coin(s, (k + 6 : U32)), coin(s, (k + 7 : U32))} <> gen.specs.go(p, s, (i + 1 : U32))

# 1 to 5 windows
def gen.specs(+s: U32) -> List<&2, D.desk.Spec>:
  gen.specs.go(Nat.add(1n, U32.to_nat((rnd(s, 99) % 5 : U32))), s, 0)

def gen.id(+s: U32, +k: U32, +n: U32) -> String:
  +i = (rnd(s, k) % (n + 1 : U32) : U32)
  Bool.pick(String, U32.is_eq(i, n), "nobody", name.of(i))

def gen.grip(+s: U32, +k: U32) -> D.desk.Grip:
  Bool.pick(D.desk.Grip, coin(s, k), D.desk.ByCorner{}, D.desk.ByTitle{})

def gen.px(+s: U32, +k: U32) -> F32:
  pick(s, k, neg(200.0), 3001)

def gen.py(+s: U32, +k: U32) -> F32:
  pick(s, k, neg(200.0), 1801)

def gen.hand.by(+c: U32, +s: U32, +k: U32, +n: U32) -> D.desk.Hand:
  match c:
    case 0:
      D.desk.Press{gen.id(s, (k + 1 : U32), n), gen.grip(s, (k + 2 : U32)), gen.px(s, (k + 3 : U32)), gen.py(s, (k + 4 : U32))}
    case 1:
      D.desk.Point{gen.px(s, (k + 3 : U32)), gen.py(s, (k + 4 : U32)), coin(s, (k + 5 : U32))}
    case 2:
      D.desk.AltKey{coin(s, (k + 5 : U32))}
    case 3:
      D.desk.Release{}
    case 4:
      D.desk.Cancel{}
    case 5:
      D.desk.Raise{gen.id(s, (k + 1 : U32), n)}
    case 6:
      D.desk.Open{gen.id(s, (k + 1 : U32), n)}
    case 7:
      D.desk.Close{gen.id(s, (k + 1 : U32), n)}
    case 8:
      D.desk.Resized{gen.size.w(s, (k + 6 : U32)), gen.size.h(s, (k + 6 : U32))}
    case other:
      D.desk.Restore{}
def gen.hand(+s: U32, +k: U32, +n: U32) -> D.desk.Hand:
  gen.hand.by((rnd(s, k) % 10 : U32), s, k, n)


def gen.hands(m: Nat, +s: U32, +k: U32, +n: U32) -> List<&2, D.desk.Hand>:
  match m:
    case 0n:
      [D.desk.Release{}]
    case 1n+p:
      gen.hand(s, k, n) <> gen.hands(p, s, (k + 8 : U32), n)

def len(+sp: List<&2, D.desk.Spec>) -> U32:
  U32.from_nat(List.length(&2, D.desk.Spec, sp))

# a desk reached by a run of hands (up to 30), nothing in hand at the end
def gen.desk(+s: U32, +magnet: Bool, +sp: List<&2, D.desk.Spec>) -> D.desk.Desk:
  D.desk.steps(magnet, sp, gen.hands(U32.to_nat((rnd(s, 98) % 31 : U32)), s, 1000, len(sp)), D.desk.factory(sp, gen.size.w(s, 90), gen.size.h(s, 90)))

# every window on the desk, as reachable promises
def ok.win(+dw: F32, +dh: F32, +w: D.desk.Win) -> Bool:
  D.desk.Win{_, D.desk.Rect{+x, +y, +ww, +hh}, _} = w
  +keep = F32.min(80.0, ww)
  +inside = (F32.min((x + ww : F32), dw) - F32.max(x, 0.0) : F32)
  (inside >= keep : F32) && (y >= 0.0 : F32) && (y <= F32.max(0.0, (dh - 28.0 : F32)) : F32)

def ok.wins(+dw: F32, +dh: F32, ws: List<&2, D.desk.Win>) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{+w, +t}:
      ok.win(dw, dh, w) && ok.wins(dw, dh, t)

def all.reachable(+d: D.desk.Desk) -> Bool:
  +ws = k.wins(d)
  +dw = k.dw(d)
  +dh = k.dh(d)
  ok.wins(dw, dh, ws)

def same(+a: D.desk.Desk, +b: D.desk.Desk) -> Bool:
  String.eq(desk.show(a), desk.show(b))

def stack.of(ws: List<&2, D.desk.Win>) -> String:
  match ws:
    case Nil{}:
      ""
    case Con{D.desk.Win{+i, _, _}, +t}:
      i ++ "," ++ stack.of(t)

def stack(+d: D.desk.Desk) -> String:
  D.desk.Desk{+ws, _, _, _} = d
  stack.of(ws)

def specs.stack(sp: List<&2, D.desk.Spec>) -> String:
  match sp:
    case Nil{}:
      ""
    case Con{D.desk.Spec{+i, _, _, _, _, _, _}, +t}:
      i ++ "," ++ specs.stack(t)

def nth.spec(sp: List<&2, D.desk.Spec>, +i: U32) -> D.desk.Spec:
  match sp:
    case Nil{}:
      spec.a()
    case Con{+x, +t}:
      Bool.pick(D.desk.Spec, U32.is_eq(i, 0), x, nth.spec(t, (i - 1 : U32)))

def known(+s: U32, +k: U32, +sp: List<&2, D.desk.Spec>) -> D.desk.Spec:
  nth.spec(sp, (rnd(s, k) % len(sp) : U32))

def spec.id(+x: D.desk.Spec) -> String:
  D.desk.Spec{+i, _, _, _, _, _, _} = x
  i

def has.edge(+v: F32, xs: List<&2, F32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+x, +t}:
      F32.is_eq(x, v) || has.edge(v, t)

def edges.x(os: List<&2, D.desk.Rect>) -> List<&2, F32>:
  match os:
    case Nil{}:
      []
    case Con{D.desk.Rect{+x, _, +w, _}, +t}:
      x <> (x + w : F32) <> edges.x(t)

def edges.y(os: List<&2, D.desk.Rect>) -> List<&2, F32>:
  match os:
    case Nil{}:
      []
    case Con{D.desk.Rect{_, +y, _, +h}, +t}:
      y <> (y + h : F32) <> edges.y(t)

def edges.all.x(+sw: F32, os: List<&2, D.desk.Rect>) -> List<&2, F32>:
  0.0 <> sw <> edges.x(os)

def edges.all.y(+sh: F32, os: List<&2, D.desk.Rect>) -> List<&2, F32>:
  0.0 <> sh <> edges.y(os)

def close(+a: F32, +b: F32, +reach: F32) -> Bool:
  (D.desk.abs((a - b : F32)) <= reach : F32)

def names(ws: List<&2, D.desk.Win>) -> List<&2, String>:
  match ws:
    case Nil{}:
      []
    case Con{D.desk.Win{+i, _, _}, +t}:
      i <> names(t)

def min.ok(+mw: F32, +mh: F32, m: Maybe<&2, D.desk.Win>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{D.desk.Win{_, D.desk.Rect{_, _, +w, +h}, _}}:
      (w >= mw : F32) && (h >= mh : F32)

def cat(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{+x, +t}:
      x ++ "," ++ cat(t)

def sorted.stack(+d: D.desk.Desk) -> String:
  D.desk.Desk{+ws, _, _, _} = d
  cat(List.sort(~String, ~D.desk.str.le, names(ws)))

def spec.names(sp: List<&2, D.desk.Spec>) -> List<&2, String>:
  match sp:
    case Nil{}:
      []
    case Con{D.desk.Spec{+i, _, _, _, _, _, _}, +t}:
      i <> spec.names(t)

def specs.sorted(+sp: List<&2, D.desk.Spec>) -> String:
  cat(List.sort(~String, ~D.desk.str.le, spec.names(sp)))

# the properties, each a case of seed s
def prop.c0(+s: U32) -> Bool:
  +sp = gen.specs(s)
  +magnet = coin(s, 97)
  +d = gen.desk(s, magnet, sp)
  +x = known(s, 300, sp)
  +w = spec.id(x)
  +sw = gen.size.w(s, 310)
  +sh = gen.size.h(s, 310)
  +rr = gen.rect(s, 320)
  +os = gen.rects(U32.to_nat((rnd(s, 329) % 4 : U32)), s, 330)
  +reach = pick(s, 340, 0.0, 21)
  +g = gen.grip(s, 341)
  # snapEdges is idempotent, by the title and by the corner
  +once = D.desk.snap(g, reach, sw, sh, os, rr)
  String.eq(rect.show(D.desk.snap(g, reach, sw, sh, os, once)), rect.show(once))

def prop.c1(+s: U32) -> Bool:
  +sp = gen.specs(s)
  +magnet = coin(s, 97)
  +d = gen.desk(s, magnet, sp)
  +x = known(s, 300, sp)
  +w = spec.id(x)
  +sw = gen.size.w(s, 310)
  +sh = gen.size.h(s, 310)
  +rr = gen.rect(s, 320)
  +os = gen.rects(U32.to_nat((rnd(s, 329) % 4 : U32)), s, 330)
  +reach = pick(s, 340, 0.0, 21)
  +g = gen.grip(s, 341)
  # by the title: an edge moves at most its reach, only onto an edge, the size stays
  +n = D.desk.snap(D.desk.ByTitle{}, reach, sw, sh, os, rr)
  +x0 = r.x(rr)
  +y0 = r.y(rr)
  +w0 = r.w(rr)
  +h0 = r.h(rr)
  +x1 = r.x(n)
  +y1 = r.y(n)
  +w1 = r.w(n)
  +h1 = r.h(n)
  +xs = edges.all.x(sw, os)
  +ys = edges.all.y(sh, os)
  close(x0, x1, reach) && close(y0, y1, reach) && F32.is_eq(w0, w1) && F32.is_eq(h0, h1) && (F32.is_eq(x0, x1) || has.edge(x1, xs) || has.edge((x1 + w1 : F32), xs)) && (F32.is_eq(y0, y1) || has.edge(y1, ys) || has.edge((y1 + h1 : F32), ys))

def prop.c2(+s: U32) -> Bool:
  +sp = gen.specs(s)
  +magnet = coin(s, 97)
  +d = gen.desk(s, magnet, sp)
  +x = known(s, 300, sp)
  +w = spec.id(x)
  +sw = gen.size.w(s, 310)
  +sh = gen.size.h(s, 310)
  +rr = gen.rect(s, 320)
  +os = gen.rects(U32.to_nat((rnd(s, 329) % 4 : U32)), s, 330)
  +reach = pick(s, 340, 0.0, 21)
  +g = gen.grip(s, 341)
  # reachable is idempotent, keeps 80 px inside and never changes the size
  +once = D.desk.reachable(sw, sh, rr)
  +w0 = r.w(rr)
  +h0 = r.h(rr)
  +w1 = r.w(once)
  +h1 = r.h(once)
  String.eq(rect.show(D.desk.reachable(sw, sh, once)), rect.show(once)) && all.reachable(D.desk.Desk{[D.desk.Win{"w", once, True{}}], None{}, sw, sh}) && F32.is_eq(w0, w1) && F32.is_eq(h0, h1)

def prop.c3(+s: U32) -> Bool:
  +sp = gen.specs(s)
  +magnet = coin(s, 97)
  +d = gen.desk(s, magnet, sp)
  +x = known(s, 300, sp)
  +w = spec.id(x)
  +sw = gen.size.w(s, 310)
  +sh = gen.size.h(s, 310)
  +rr = gen.rect(s, 320)
  +os = gen.rects(U32.to_nat((rnd(s, 329) % 4 : U32)), s, 330)
  +reach = pick(s, 340, 0.0, 21)
  +g = gen.grip(s, 341)
  # the corner never takes a window below its minimum (when the minimum fits)
  +mw = s.mw(x)
  +mh = s.mh(x)
  +dw = k.dw(d)
  +dh = k.dh(d)
  +d1 = D.desk.steps(magnet, sp, [D.desk.Open{w}, D.desk.Press{w, D.desk.ByCorner{}, gen.px(s, 350), gen.py(s, 351)}, D.desk.Point{gen.px(s, 352), gen.py(s, 353), False{}}, D.desk.Release{}], d)
  Bool.not((mw <= dw : F32) && (mh <= dh : F32)) || min.ok(mw, mh, D.desk.find(w, d1))

def prop.c4(+s: U32) -> Bool:
  +sp = gen.specs(s)
  +magnet = coin(s, 97)
  +d = gen.desk(s, magnet, sp)
  +x = known(s, 300, sp)
  +w = spec.id(x)
  +sw = gen.size.w(s, 310)
  +sh = gen.size.h(s, 310)
  +rr = gen.rect(s, 320)
  +os = gen.rects(U32.to_nat((rnd(s, 329) % 4 : U32)), s, 330)
  +reach = pick(s, 340, 0.0, 21)
  +g = gen.grip(s, 341)
  # Esc leaves the photo
  +taken = D.desk.step(magnet, sp, D.desk.Press{w, D.desk.ByTitle{}, gen.px(s, 360), gen.py(s, 361)}, D.desk.step(magnet, sp, D.desk.Open{w}, d))
  same(D.desk.steps(magnet, sp, [D.desk.Point{gen.px(s, 362), gen.py(s, 363), False{}}, D.desk.Cancel{}], taken), D.desk.set.carry(taken, None{}))

def prop.c5(+s: U32) -> Bool:
  +sp = gen.specs(s)
  +magnet = coin(s, 97)
  +d = gen.desk(s, magnet, sp)
  +x = known(s, 300, sp)
  +w = spec.id(x)
  +sw = gen.size.w(s, 310)
  +sh = gen.size.h(s, 310)
  +rr = gen.rect(s, 320)
  +os = gen.rects(U32.to_nat((rnd(s, 329) % 4 : U32)), s, 330)
  +reach = pick(s, 340, 0.0, 21)
  +g = gen.grip(s, 341)
  # moving or letting go with nothing in hand does nothing
  same(D.desk.step(magnet, sp, D.desk.Point{gen.px(s, 370), gen.py(s, 371), True{}}, d), d) && same(D.desk.step(magnet, sp, D.desk.Release{}, d), d)

def prop.c6(+s: U32) -> Bool:
  +sp = gen.specs(s)
  +magnet = coin(s, 97)
  +d = gen.desk(s, magnet, sp)
  +x = known(s, 300, sp)
  +w = spec.id(x)
  +sw = gen.size.w(s, 310)
  +sh = gen.size.h(s, 310)
  +rr = gen.rect(s, 320)
  +os = gen.rects(U32.to_nat((rnd(s, 329) % 4 : U32)), s, 330)
  +reach = pick(s, 340, 0.0, 21)
  +g = gen.grip(s, 341)
  # Press and Open bring a window to the front
  +opened = D.desk.step(magnet, sp, D.desk.Open{w}, d)
  String.eq(front(opened), w) && String.eq(front(D.desk.step(magnet, sp, D.desk.Press{w, D.desk.ByTitle{}, gen.px(s, 380), gen.py(s, 381)}, opened)), w)

def prop.c7(+s: U32) -> Bool:
  +sp = gen.specs(s)
  +magnet = coin(s, 97)
  +d = gen.desk(s, magnet, sp)
  +x = known(s, 300, sp)
  +w = spec.id(x)
  +sw = gen.size.w(s, 310)
  +sh = gen.size.h(s, 310)
  +rr = gen.rect(s, 320)
  +os = gen.rects(U32.to_nat((rnd(s, 329) % 4 : U32)), s, 330)
  +reach = pick(s, 340, 0.0, 21)
  +g = gen.grip(s, 341)
  # raising the one in front changes nothing
  +f = front(d)
  Bool.not(D.desk.is.open(f, d)) || same(D.desk.step(magnet, sp, D.desk.Raise{f}, d), d)

def prop.c8(+s: U32) -> Bool:
  +sp = gen.specs(s)
  +magnet = coin(s, 97)
  +d = gen.desk(s, magnet, sp)
  +x = known(s, 300, sp)
  +w = spec.id(x)
  +sw = gen.size.w(s, 310)
  +sh = gen.size.h(s, 310)
  +rr = gen.rect(s, 320)
  +os = gen.rects(U32.to_nat((rnd(s, 329) % 4 : U32)), s, 330)
  +reach = pick(s, 340, 0.0, 21)
  +g = gen.grip(s, 341)
  # Close does not reorder
  +d1 = D.desk.step(magnet, sp, D.desk.Close{w}, d)
  String.eq(stack(d1), stack(d)) && Bool.not(D.desk.is.open(w, d1))

def prop.c9(+s: U32) -> Bool:
  +sp = gen.specs(s)
  +magnet = coin(s, 97)
  +d = gen.desk(s, magnet, sp)
  +x = known(s, 300, sp)
  +w = spec.id(x)
  +sw = gen.size.w(s, 310)
  +sh = gen.size.h(s, 310)
  +rr = gen.rect(s, 320)
  +os = gen.rects(U32.to_nat((rnd(s, 329) % 4 : U32)), s, 330)
  +reach = pick(s, 340, 0.0, 21)
  +g = gen.grip(s, 341)
  # one window per spec, whatever comes
  String.eq(sorted.stack(d), specs.sorted(sp))

def prop.c10(+s: U32) -> Bool:
  +sp = gen.specs(s)
  +magnet = coin(s, 97)
  +d = gen.desk(s, magnet, sp)
  +x = known(s, 300, sp)
  +w = spec.id(x)
  +sw = gen.size.w(s, 310)
  +sh = gen.size.h(s, 310)
  +rr = gen.rect(s, 320)
  +os = gen.rects(U32.to_nat((rnd(s, 329) % 4 : U32)), s, 330)
  +reach = pick(s, 340, 0.0, 21)
  +g = gen.grip(s, 341)
  # after any run of hands every window is reachable
  all.reachable(d)

def prop.c11(+s: U32) -> Bool:
  +sp = gen.specs(s)
  +magnet = coin(s, 97)
  +d = gen.desk(s, magnet, sp)
  +x = known(s, 300, sp)
  +w = spec.id(x)
  +sw = gen.size.w(s, 310)
  +sh = gen.size.h(s, 310)
  +rr = gen.rect(s, 320)
  +os = gen.rects(U32.to_nat((rnd(s, 329) % 4 : U32)), s, 330)
  +reach = pick(s, 340, 0.0, 21)
  +g = gen.grip(s, 341)
  # after the browser shrinks every window keeps 80 px of its title inside
  all.reachable(D.desk.step(magnet, sp, D.desk.Resized{sw, sh}, d))

def prop.c12(+s: U32) -> Bool:
  +sp = gen.specs(s)
  +magnet = coin(s, 97)
  +d = gen.desk(s, magnet, sp)
  +x = known(s, 300, sp)
  +w = spec.id(x)
  +sw = gen.size.w(s, 310)
  +sh = gen.size.h(s, 310)
  +rr = gen.rect(s, 320)
  +os = gen.rects(U32.to_nat((rnd(s, 329) % 4 : U32)), s, 330)
  +reach = pick(s, 340, 0.0, 21)
  +g = gen.grip(s, 341)
  # a notice or a smaller browser and back: drawn where chosen
  +dw = k.dw(d)
  +dh = k.dh(d)
  +small = D.desk.step.chosen(magnet, sp, D.desk.Resized{sw, sh}, D.desk.Both{d, D.desk.chosen.of(d)})
  +back = D.desk.step.chosen(magnet, sp, D.desk.Resized{dw, dh}, small)
  all.reachable(b.desk(small)) && String.eq(D.desk.save(b.desk(back)), D.desk.save(d))

def prop.c13(+s: U32) -> Bool:
  +sp = gen.specs(s)
  +magnet = coin(s, 97)
  +d = gen.desk(s, magnet, sp)
  +x = known(s, 300, sp)
  +w = spec.id(x)
  +sw = gen.size.w(s, 310)
  +sh = gen.size.h(s, 310)
  +rr = gen.rect(s, 320)
  +os = gen.rects(U32.to_nat((rnd(s, 329) % 4 : U32)), s, 330)
  +reach = pick(s, 340, 0.0, 21)
  +g = gen.grip(s, 341)
  # Restore is the factory
  +dw = k.dw(d)
  +dh = k.dh(d)
  same(D.desk.step(magnet, sp, D.desk.Restore{}, d), D.desk.factory(sp, dw, dh))

def prop.c14(+s: U32) -> Bool:
  +sp = gen.specs(s)
  +magnet = coin(s, 97)
  +d = gen.desk(s, magnet, sp)
  +x = known(s, 300, sp)
  +w = spec.id(x)
  +sw = gen.size.w(s, 310)
  +sh = gen.size.h(s, 310)
  +rr = gen.rect(s, 320)
  +os = gen.rects(U32.to_nat((rnd(s, 329) % 4 : U32)), s, 330)
  +reach = pick(s, 340, 0.0, 21)
  +g = gen.grip(s, 341)
  # the factory: one window per spec in their order, every one reachable, nothing in hand
  +f = D.desk.factory(sp, sw, sh)
  String.eq(stack(f), specs.stack(sp)) && all.reachable(f) && String.eq(carry.show(k.carry(f)), "free")

def prop.c15(+s: U32) -> Bool:
  +sp = gen.specs(s)
  +magnet = coin(s, 97)
  +d = gen.desk(s, magnet, sp)
  +x = known(s, 300, sp)
  +w = spec.id(x)
  +sw = gen.size.w(s, 310)
  +sh = gen.size.h(s, 310)
  +rr = gen.rect(s, 320)
  +os = gen.rects(U32.to_nat((rnd(s, 329) % 4 : U32)), s, 330)
  +reach = pick(s, 340, 0.0, 21)
  +g = gen.grip(s, 341)
  # reads back what it saved (the page's reading of the text: its windows and stack)
  +ws = k.wins(d)
  +dw = k.dw(d)
  +dh = k.dh(d)
  String.eq(restored.show(D.desk.restore(sp, dw, dh, Some{Some{D.desk.Saved{names(ws), ws}}})), "saved " ++ desk.show(d))


def prop(+p: U32, +s: U32) -> Bool:
  match p:
    case 0:
      prop.c0(s)
    case 1:
      prop.c1(s)
    case 2:
      prop.c2(s)
    case 3:
      prop.c3(s)
    case 4:
      prop.c4(s)
    case 5:
      prop.c5(s)
    case 6:
      prop.c6(s)
    case 7:
      prop.c7(s)
    case 8:
      prop.c8(s)
    case 9:
      prop.c9(s)
    case 10:
      prop.c10(s)
    case 11:
      prop.c11(s)
    case 12:
      prop.c12(s)
    case 13:
      prop.c13(s)
    case 14:
      prop.c14(s)
    case other:
      prop.c15(s)

# property p failed on how many of the 2^depth seeds from s; the halves
# are parallel calls
def fails(depth: Nat, +p: U32, +s: U32) -> U32:
  match depth:
    case 0n:
      Bool.pick(U32, prop(p, s), 0, 1)
    case 1n+(+n):
      a b = fails(n, p, (s * 2 : U32)) fails(n, p, ((s * 2 : U32) + 1 : U32))
      (a + b : U32)

def prop.name(+p: U32) -> String:
  match p:
    case 0:
      "snap idempotent"
    case 1:
      "snap by reach onto edges"
    case 2:
      "reachable idempotent, 80 px, size"
    case 3:
      "corner keeps the minimum"
    case 4:
      "Esc leaves the photo"
    case 5:
      "nothing in hand"
    case 6:
      "Press and Open to the front"
    case 7:
      "raise the front"
    case 8:
      "Close does not reorder"
    case 9:
      "one window per spec"
    case 10:
      "every window reachable"
    case 11:
      "reachable after shrinking"
    case 12:
      "chosen comes back"
    case 13:
      "Restore is the factory"
    case 14:
      "factory"
    case other:
      "saved reads back"

def prop.t(+p: U32) -> T:
  +f = fails(8n, p, (20261214 + (p * 7919 : U32) : U32))
  T{"property " ++ prop.name(p) ++ ": " ++ U32.show(f) ++ " of 256 failed", U32.is_eq(f, 0)}

# the 16 properties split in halves as well: all 16 x 256 cases are parallel
def props.tree(depth: Nat, +p: U32) -> List<&2, T>:
  match depth:
    case 0n:
      [prop.t(p)]
    case 1n+(+n):
      a b = props.tree(n, (p * 2 : U32)) props.tree(n, ((p * 2 : U32) + 1 : U32))
      List.append(&2, T, a, b)

def props() -> List<&2, T>:
  props.tree(4n, 0)

def count(ts: List<&2, T>, +ok: Nat, +all: Nat, +out: String) -> String:
  match ts:
    case Nil{}:
      out ++ "PASS: " ++ Nat.show(ok) ++ " / " ++ Nat.show(all)
    case Con{T{+n, +o}, +t}:
      count(t, Bool.pick(Nat, o, Nat.add(ok, 1n), ok), Nat.add(all, 1n), Bool.pick(String, o, out, out ++ "FAIL: " ++ n ++ "\n"))

def report() -> String:
  count(List.append(&2, T, worked(), props()), 0n, 0n, "")

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(report())
