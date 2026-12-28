import Base

# A desk of free windows that overlap (as a desktop's, or AASpectra's
# floating forms): moved by the title bar, stretched by the bottom right
# corner, brought to the front by a click, opened and closed, pulled by a
# magnet to the edges of the desk and of the other open windows, always
# reachable. Pure: the page measures the desk and the pointer and hands
# them in as `desk.Hand`s; `desk.place` says where to draw each window.
#
# A port of AAnalyzer.Desk (AASpectra, aanalyzer-frontend-reflex
# src/AAnalyzer/Desk.hs, 698c6df1). Its hspec suite (test/DeskSpec.hs) is
# probe/Desk.bend's worked cases and properties. What the page keeps in the
# browser is `desk.save`'s text; reading it back is `desk.restore` of the
# page's own reading of that text (a `desk.Saved`), so this file needs no
# JSON reader.
#
# Pixels are whole numbers held in F32 (exact well past any screen); a
# pointer's displacement is rounded half to even, as Haskell's `round`.
# Every def is prefixed `desk.`.

# ---- the shapes ----

# a rectangle of the desk, in CSS px, its origin the desk's top left corner
type desk.Rect is Data:
  desk.Rect{+x: F32, +y: F32, +w: F32, +h: F32}

# what is never saved: a window's name (its key in storage and its page's
# data-win), its title, its factory place, its least size, whether it
# stretches, whether it is open at the start
type desk.Spec is Data:
  desk.Spec{+id: String, +title: String, +home: desk.Rect, +minw: F32, +minh: F32, +resizable: Bool, +open: Bool}

type desk.Win is Data:
  desk.Win{+id: String, +rect: desk.Rect, +open: Bool}

type desk.Grip is Data:
  desk.ByTitle{}
  desk.ByCorner{}

# a window in hand: which, by where, where the pointer took it and where it
# is now (px of the browser window), and whether Alt is down
type desk.Carry is Data:
  desk.Carry{+id: String, +grip: desk.Grip, +fx: F32, +fy: F32, +ax: F32, +ay: F32, +alt: Bool}

# the windows in their stacking order (the last in front; one per spec),
# the gesture under way, the desk's width and height
type desk.Desk is Data:
  desk.Desk{+wins: List<&2, desk.Win>, +carry: Maybe<&2, desk.Carry>, +dw: F32, +dh: F32}

# what comes from the mouse, the keyboard, the menus and the browser
type desk.Hand is Data:
  desk.Press{+id: String, +grip: desk.Grip, +px: F32, +py: F32}
  desk.Point{+px: F32, +py: F32, +alt: Bool}
  desk.AltKey{+alt: Bool}
  desk.Release{}
  desk.Cancel{}
  desk.Raise{+id: String}
  desk.Open{+id: String}
  desk.Close{+id: String}
  desk.Resized{+w: F32, +h: F32}
  desk.Restore{}

# where a window is drawn: its rectangle (the one in hand follows the
# pointer, unpulled), its z-index, whether it shows, whether it is in hand
type desk.Place is Data:
  desk.Place{+rect: desk.Rect, +z: U32, +open: Bool, +held: Bool}

# a window's rectangle as its user chose it
type desk.Pick is Data:
  desk.Pick{+id: String, +rect: desk.Rect}

# a saved desk, as the page read it: the stack's names and each window's
# rectangle and whether it is open
type desk.Saved is Data:
  desk.Saved{+stack: List<&2, String>, +wins: List<&2, desk.Win>}

# what a reading of the saved desk gives
type desk.Restored is Data:
  desk.FromFactory{}
  desk.FromSaved{+d: desk.Desk}
  desk.Unfit{}

# ---- rules ----

# the magnet's reach, in px
def desk.magnet.px() -> F32:
  8.0

# the height of a title bar, and how much of it stays inside the desk
def desk.title.px() -> F32:
  28.0

def desk.reach.px() -> F32:
  80.0

# the z-index of the window at the bottom
def desk.zbase() -> U32:
  10

# below this browser width a page keeps its tabs
def desk.narrow.px() -> F32:
  1000.0

def desk.windows(+w: F32) -> Bool:
  Bool.not((w < desk.narrow.px() : F32))

# the magnet pulls when on and without Alt, or off and with Alt
def desk.magnet.on(on: Bool, alt: Bool) -> Bool:
  match on:
    case True{}:
      Bool.not(alt)
    case False{}:
      alt

# ---- numbers ----

def desk.if(-A: Data, b: Bool, t: Unit -> A, e: Unit -> A) -> A:
  match b:
    case True{}:
      t(Unit{})
    case False{}:
      e(Unit{})

def desk.abs(+v: F32) -> F32:
  desk.if(F32, (v < 0.0 : F32), u => (0.0 - v : F32), u => v)

def desk.odd(+r: F32) -> Bool:
  Bool.not(F32.is_eq((F32.round((r / 2.0 : F32)) * 2.0 : F32), r))

# rounded half to even (Haskell's round)
def desk.round.at(+v: F32, +r: F32) -> F32:
  desk.if(F32, F32.is_eq((r - v : F32), 0.5) && desk.odd(r), u => (r - 1.0 : F32), u => r)

def desk.round(+v: F32) -> F32:
  desk.round.at(v, F32.round(v))

def desk.within(+lo: F32, +hi: F32, +v: F32) -> F32:
  F32.max(lo, F32.min(F32.max(lo, hi), v))

# ---- what a window may be ----

# not below the spec's least width and height
def desk.clamp.min(+s: desk.Spec, +r: desk.Rect) -> desk.Rect:
  desk.Spec{_, _, _, +mw, +mh, _, _} = s
  desk.Rect{+x, +y, +w, +h} = r
  desk.Rect{x, y, F32.max(mw, w), F32.max(mh, h)}

# its size, unless it does not fit the desk whole: then the desk's, never
# below its least
def desk.shrink.to(+dw: F32, +dh: F32, +s: desk.Spec, +r: desk.Rect) -> desk.Rect:
  desk.Spec{_, _, _, +mw, +mh, _, _} = s
  desk.Rect{+x, +y, +w, +h} = r
  desk.Rect{x, y, F32.max(mw, F32.min(w, dw)), F32.max(mh, F32.min(h, dh))}

# at least 80 px of the title bar inside the desk (all of it if narrower),
# the bar neither above the desk nor below it; the size unchanged
def desk.reachable(+dw: F32, +dh: F32, +r: desk.Rect) -> desk.Rect:
  desk.Rect{+x, +y, +w, +h} = r
  +keep = F32.min(desk.reach.px(), w)
  desk.Rect{desk.within((keep - w : F32), (dw - keep : F32), x), desk.within(0.0, (dh - desk.title.px() : F32), y), w, h}

# where a window is left: not below its least, shrunk only if it does not
# fit, reachable
def desk.settle(+dw: F32, +dh: F32, +s: desk.Spec, +r: desk.Rect) -> desk.Rect:
  desk.reachable(dw, dh, desk.shrink.to(dw, dh, s, desk.clamp.min(s, r)))

# ---- the magnet ----

# the edges of the others, along one axis (x when xs)
def desk.edges.go(+xs: Bool, os: List<&2, desk.Rect>, +acc: List<&2, F32>) -> List<&2, F32>:
  match os:
    case Nil{}:
      acc
    case Con{desk.Rect{+x, +y, +w, +h}, +t}:
      desk.edges.go(xs, t, desk.if(List<&2, F32>, xs, u => x <> (x + w : F32) <> acc, u => y <> (y + h : F32) <> acc))

def desk.edges(+xs: Bool, +size: F32, os: List<&2, desk.Rect>) -> List<&2, F32>:
  0.0 <> size <> desk.edges.go(xs, os, [])

# the better of two pulls: the smaller in size, the lower when as big
def desk.better(+a: F32, +b: F32) -> Bool:
  (desk.abs(a) < desk.abs(b) : F32) || (F32.is_eq(desk.abs(a), desk.abs(b)) && (a < b : F32))

def desk.near.keep(+d: F32, +best: Maybe<&2, F32>) -> Maybe<&2, F32>:
  match best:
    case None{}:
      Some{d}
    case Some{+b}:
      desk.if(Maybe<&2, F32>, desk.better(d, b), u => Some{d}, u => Some{b})

# among e's pulls onto each target (t - e) within reach, the best so far
def desk.near.one(+reach: F32, +e: F32, ts: List<&2, F32>, +best: Maybe<&2, F32>) -> Maybe<&2, F32>:
  match ts:
    case Nil{}:
      best
    case Con{+t, +rest}:
      +d = (t - e : F32)
      desk.near.one(reach, e, rest, desk.if(Maybe<&2, F32>, (desk.abs(d) <= reach : F32), u => desk.near.keep(d, best), u => best))

def desk.near.all(+reach: F32, es: List<&2, F32>, +ts: List<&2, F32>, +best: Maybe<&2, F32>) -> Maybe<&2, F32>:
  match es:
    case Nil{}:
      best
    case Con{+e, +rest}:
      desk.near.all(reach, rest, ts, desk.near.one(reach, e, ts, best))

def desk.or0(m: Maybe<&2, F32>) -> F32:
  match m:
    case None{}:
      0.0
    case Some{+v}:
      v

# an edge within reach of an edge of the desk or of another is pulled onto
# it: by the title the window moves (the nearest pull of each axis), by the
# corner only its right and bottom edges. Idempotent.
def desk.snap(+grip: desk.Grip, +reach: F32, +dw: F32, +dh: F32, +os: List<&2, desk.Rect>, +r: desk.Rect) -> desk.Rect:
  match grip:
    case desk.ByTitle{}:
      desk.Rect{+x, +y, +w, +h} = r
      +xs = desk.edges(True{}, dw, os)
      +ys = desk.edges(False{}, dh, os)
      desk.Rect{(x + desk.or0(desk.near.all(reach, [x, (x + w : F32)], xs, None{})) : F32), (y + desk.or0(desk.near.all(reach, [y, (y + h : F32)], ys, None{})) : F32), w, h}
    case desk.ByCorner{}:
      desk.Rect{+x, +y, +w, +h} = r
      +xs = desk.edges(True{}, dw, os)
      +ys = desk.edges(False{}, dh, os)
      desk.Rect{x, y, (w + desk.or0(desk.near.all(reach, [(x + w : F32)], xs, None{})) : F32), (h + desk.or0(desk.near.all(reach, [(y + h : F32)], ys, None{})) : F32)}

# ---- the desk ----

def desk.spec.of(+specs: List<&2, desk.Spec>, +id: String) -> Maybe<&2, desk.Spec>:
  match specs:
    case Nil{}:
      None{}
    case Con{+s, +t}:
      desk.Spec{+i, _, _, _, _, _, _} = s
      desk.if(Maybe<&2, desk.Spec>, String.eq(i, id), u => Some{s}, u => desk.spec.of(t, id))

def desk.find.go(+id: String, ws: List<&2, desk.Win>) -> Maybe<&2, desk.Win>:
  match ws:
    case Nil{}:
      None{}
    case Con{+w, +t}:
      desk.Win{+i, _, _} = w
      desk.if(Maybe<&2, desk.Win>, String.eq(i, id), u => Some{w}, u => desk.find.go(id, t))

def desk.find(+id: String, +d: desk.Desk) -> Maybe<&2, desk.Win>:
  desk.Desk{+ws, _, _, _} = d
  desk.find.go(id, ws)

def desk.is.open.m(m: Maybe<&2, desk.Win>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{desk.Win{_, _, +o}}:
      o

def desk.is.open(+id: String, +d: desk.Desk) -> Bool:
  desk.is.open.m(desk.find(id, d))

def desk.open.wins(ws: List<&2, desk.Win>) -> List<&2, desk.Win>:
  match ws:
    case Nil{}:
      []
    case Con{+w, +t}:
      desk.Win{_, _, +o} = w
      desk.if(List<&2, desk.Win>, o, u => w <> desk.open.wins(t), u => desk.open.wins(t))

# every spec at its factory place, made to fit, stacked in the order given
def desk.factory.wins(+dw: F32, +dh: F32, specs: List<&2, desk.Spec>) -> List<&2, desk.Win>:
  match specs:
    case Nil{}:
      []
    case Con{+s, +t}:
      desk.Spec{+i, _, +r, _, _, _, +o} = s
      desk.Win{i, desk.settle(dw, dh, s, r), o} <> desk.factory.wins(dw, dh, t)

def desk.factory(+specs: List<&2, desk.Spec>, +dw: F32, +dh: F32) -> desk.Desk:
  desk.Desk{desk.factory.wins(dw, dh, specs), None{}, dw, dh}

# a window taken out of the stack, and the stack without it
type desk.Cut is Data:
  desk.Cut{+got: Maybe<&2, desk.Win>, +rest: List<&2, desk.Win>}

# to the front of the stack (the one in front does not move)
def desk.split(+id: String, ws: List<&2, desk.Win>, +before: List<&2, desk.Win>) -> desk.Cut:
  match ws:
    case Nil{}:
      desk.Cut{None{}, List.reverse(&2, desk.Win, before)}
    case Con{+w, +t}:
      desk.Win{+i, _, _} = w
      desk.if(desk.Cut, String.eq(i, id), u => desk.Cut{Some{w}, List.append(&2, desk.Win, List.reverse(&2, desk.Win, before), t)}, u => desk.split(id, t, w <> before))

def desk.raise.got(got: Maybe<&2, desk.Win>, rest: List<&2, desk.Win>, +ws: List<&2, desk.Win>) -> List<&2, desk.Win>:
  match got:
    case None{}:
      ws
    case Some{+w}:
      List.append(&2, desk.Win, rest, [w])

def desk.raise.m(m: desk.Cut, +ws: List<&2, desk.Win>) -> List<&2, desk.Win>:
  desk.Cut{got, rest} = m
  desk.raise.got(got, rest, ws)

def desk.raise(+id: String, +d: desk.Desk) -> desk.Desk:
  desk.Desk{+ws, +c, +dw, +dh} = d
  desk.Desk{desk.raise.m(desk.split(id, ws, []), ws), c, dw, dh}

def desk.set.carry(+d: desk.Desk, c: Maybe<&2, desk.Carry>) -> desk.Desk:
  desk.Desk{+ws, _, +dw, +dh} = d
  desk.Desk{ws, c, dw, dh}

def desk.set.wins(+d: desk.Desk, ws: List<&2, desk.Win>) -> desk.Desk:
  desk.Desk{_, +c, +dw, +dh} = d
  desk.Desk{ws, c, dw, dh}

def desk.floating.by(+dw: F32, +dh: F32, +s: desk.Spec, g: desk.Grip, +x: F32, +y: F32, +w: F32, +h: F32, +dx: F32, +dy: F32) -> desk.Rect:
  match g:
    case desk.ByTitle{}:
      desk.reachable(dw, dh, desk.Rect{(x + dx : F32), (y + dy : F32), w, h})
    case desk.ByCorner{}:
      desk.clamp.min(s, desk.Rect{x, y, (w + dx : F32), (h + dy : F32)})

# the rectangle of the window in hand: the photo's plus the pointer's
# displacement, at its corner (by the title) or in its size (by the
# corner), never below its least; reachable while carried
def desk.floating(+dw: F32, +dh: F32, +s: desk.Spec, +c: desk.Carry, +r: desk.Rect) -> desk.Rect:
  desk.Carry{_, +g, +fx, +fy, +ax, +ay, _} = c
  desk.Rect{+x, +y, +w, +h} = r
  +dx = desk.round((ax - fx : F32))
  +dy = desk.round((ay - fy : F32))
  desk.floating.by(dw, dh, s, g, x, y, w, h, dx, dy)

# the rectangles of the open windows but one
def desk.others(+id: String, ws: List<&2, desk.Win>) -> List<&2, desk.Rect>:
  match ws:
    case Nil{}:
      []
    case Con{desk.Win{+i, +r, +o}, +t}:
      desk.if(List<&2, desk.Rect>, o && Bool.not(String.eq(i, id)), u => r <> desk.others(id, t), u => desk.others(id, t))

# one window's rectangle replaced
def desk.with.rect(+id: String, +r: desk.Rect, ws: List<&2, desk.Win>) -> List<&2, desk.Win>:
  match ws:
    case Nil{}:
      []
    case Con{+w, +t}:
      desk.Win{+i, _, +o} = w
      desk.if(desk.Win, String.eq(i, id), u => desk.Win{i, r, o}, u => w) <> desk.with.rect(id, r, t)

# the window in hand let go: where the pointer took it, pulled by the
# magnet if on, not below its least, reachable
def desk.let.go.at(+magnet: Bool, +c: desk.Carry, +d: desk.Desk, +s: desk.Spec, +w: desk.Win) -> desk.Desk:
  desk.Carry{+id, +g, _, _, _, _, +alt} = c
  desk.Desk{+ws, _, +dw, +dh} = d
  desk.Win{_, +r, _} = w
  +loose = desk.floating(dw, dh, s, c, r)
  +pulled = desk.if(desk.Rect, desk.magnet.on(magnet, alt), u => desk.snap(g, desk.magnet.px(), dw, dh, desk.others(id, ws), loose), u => loose)
  desk.set.wins(d, desk.with.rect(id, desk.settle(dw, dh, s, pulled), ws))

def desk.let.go.m(+magnet: Bool, +c: desk.Carry, +d: desk.Desk, ms: Maybe<&2, desk.Spec>, mw: Maybe<&2, desk.Win>) -> desk.Desk:
  match ms mw:
    case Some{+s} Some{+w}:
      desk.let.go.at(magnet, c, d, s, w)
    case _ _:
      d

def desk.let.go(+magnet: Bool, +specs: List<&2, desk.Spec>, +c: desk.Carry, +d: desk.Desk) -> desk.Desk:
  desk.Carry{+id, _, _, _, _, _, _} = c
  desk.let.go.m(magnet, c, d, desk.spec.of(specs, id), desk.find(id, d))

# open one (made to fit)
def desk.opened(+id: String, +dw: F32, +dh: F32, +s: desk.Spec, ws: List<&2, desk.Win>) -> List<&2, desk.Win>:
  match ws:
    case Nil{}:
      []
    case Con{+w, +t}:
      desk.Win{+i, +r, +o} = w
      desk.if(desk.Win, String.eq(i, id), u => desk.Win{i, desk.settle(dw, dh, s, r), True{}}, u => w) <> desk.opened(id, dw, dh, s, t)

def desk.closed(+id: String, ws: List<&2, desk.Win>) -> List<&2, desk.Win>:
  match ws:
    case Nil{}:
      []
    case Con{+w, +t}:
      desk.Win{+i, +r, +o} = w
      desk.if(desk.Win, String.eq(i, id), u => desk.Win{i, r, False{}}, u => w) <> desk.closed(id, t)

def desk.fitted.one(m: Maybe<&2, desk.Spec>, +dw: F32, +dh: F32, +w: desk.Win) -> desk.Win:
  match m:
    case Some{+s}:
      desk.Win{+i, +r, +o} = w
      desk.if(desk.Win, desk.windows(dw), u => desk.Win{i, desk.settle(dw, dh, s, r), o}, u => w)
    case None{}:
      w

# each window made to fit a desk of dw x dh (from 1000 px only)
def desk.fitted(+specs: List<&2, desk.Spec>, +dw: F32, +dh: F32, ws: List<&2, desk.Win>) -> List<&2, desk.Win>:
  match ws:
    case Nil{}:
      []
    case Con{+w, +t}:
      desk.Win{+i, _, _} = w
      desk.fitted.one(desk.spec.of(specs, i), dw, dh, w) <> desk.fitted(specs, dw, dh, t)

def desk.carry.id.is(c: Maybe<&2, desk.Carry>, +id: String) -> Bool:
  match c:
    case None{}:
      False{}
    case Some{desk.Carry{+i, _, _, _, _, _, _}}:
      String.eq(i, id)

def desk.takes(g: desk.Grip, +rz: Bool) -> Bool:
  match g:
    case desk.ByTitle{}:
      True{}
    case desk.ByCorner{}:
      rz

# Press: take an open window (by its corner only if it stretches) and bring
# it to the front
def desk.press(+id: String, +g: desk.Grip, +px: F32, +py: F32, +d: desk.Desk, ms: Maybe<&2, desk.Spec>) -> desk.Desk:
  match ms:
    case None{}:
      d
    case Some{desk.Spec{_, _, _, _, _, +rz, _}}:
      desk.if(desk.Desk, desk.is.open(id, d), u => desk.set.carry(desk.raise(id, d), desk.if(Maybe<&2, desk.Carry>, desk.takes(g, rz), v => Some{desk.Carry{id, g, px, py, px, py, False{}}}, v => None{})), u => d)

def desk.step.open(ms: Maybe<&2, desk.Spec>, +id: String, +d: desk.Desk) -> desk.Desk:
  match ms:
    case None{}:
      d
    case Some{+s}:
      desk.Desk{+ws, +c, +dw, +dh} = d
      desk.raise(id, desk.Desk{desk.opened(id, dw, dh, s, ws), c, dw, dh})

# what does not depend on a window in hand
def desk.step.any(+specs: List<&2, desk.Spec>, +h: desk.Hand, +d: desk.Desk) -> desk.Desk:
  match h:
    case desk.Raise{+id}:
      desk.if(desk.Desk, desk.is.open(id, d), u => desk.raise(id, d), u => d)
    case desk.Open{+id}:
      desk.step.open(desk.spec.of(specs, id), id, d)
    case desk.Close{+id}:
      desk.Desk{+ws, +c, +dw, +dh} = d
      desk.Desk{desk.closed(id, ws), desk.if(Maybe<&2, desk.Carry>, desk.carry.id.is(c, id), u => None{}, u => c), dw, dh}
    case desk.Resized{+w, +hh}:
      desk.Desk{+ws, +c, _, _} = d
      desk.Desk{desk.fitted(specs, w, hh, ws), c, w, hh}
    case desk.Restore{}:
      desk.Desk{_, _, +dw, +dh} = d
      desk.factory(specs, dw, dh)
    case other:
      d

def desk.step.held(+magnet: Bool, +specs: List<&2, desk.Spec>, +c: desk.Carry, +h: desk.Hand, +d: desk.Desk) -> desk.Desk:
  desk.Carry{+id, +g, +fx, +fy, +ax, +ay, +alt} = c
  match h:
    case desk.Point{+px, +py, +a}:
      desk.set.carry(d, Some{desk.Carry{id, g, fx, fy, px, py, a}})
    case desk.AltKey{+a}:
      desk.set.carry(d, Some{desk.Carry{id, g, fx, fy, ax, ay, a}})
    case desk.Release{}:
      desk.set.carry(desk.let.go(magnet, specs, c, d), None{})
    case desk.Cancel{}:
      desk.set.carry(d, None{})
    case desk.Press{+i, +gg, +px, +py}:
      d
    case other:
      desk.step.any(specs, other, d)

def desk.step.free(+specs: List<&2, desk.Spec>, +h: desk.Hand, +d: desk.Desk) -> desk.Desk:
  match h:
    case desk.Press{+id, +g, +px, +py}:
      desk.press(id, g, px, py, d, desk.spec.of(specs, id))
    case other:
      desk.step.any(specs, other, d)

def desk.step.c(+magnet: Bool, +specs: List<&2, desk.Spec>, +h: desk.Hand, +d: desk.Desk, c: Maybe<&2, desk.Carry>) -> desk.Desk:
  match c:
    case None{}:
      desk.step.free(specs, h, d)
    case Some{+k}:
      desk.step.held(magnet, specs, k, h, d)

# the desk after what comes. Taking a closed window, an unknown one, or one
# while another is in hand does nothing; moving or letting go with nothing in
# hand neither. Letting go pulls to the magnet and keeps it reachable; Esc
# leaves the photo.
def desk.step(+magnet: Bool, +specs: List<&2, desk.Spec>, +h: desk.Hand, +d: desk.Desk) -> desk.Desk:
  desk.Desk{_, +c, _, _} = d
  desk.step.c(magnet, specs, h, d, c)

# a run of hands, one after another
def desk.steps(+magnet: Bool, +specs: List<&2, desk.Spec>, hs: List<&2, desk.Hand>, +d: desk.Desk) -> desk.Desk:
  match hs:
    case Nil{}:
      d
    case Con{+h, +t}:
      desk.steps(magnet, specs, t, desk.step(magnet, specs, h, d))

# ---- what its user chose ----

def desk.chosen(ws: List<&2, desk.Win>) -> List<&2, desk.Pick>:
  match ws:
    case Nil{}:
      []
    case Con{desk.Win{+i, +r, _}, +t}:
      desk.Pick{i, r} <> desk.chosen(t)

def desk.chosen.of(+d: desk.Desk) -> List<&2, desk.Pick>:
  desk.Desk{+ws, _, _, _} = d
  desk.chosen(ws)

def desk.pick.of(+id: String, ch: List<&2, desk.Pick>) -> Maybe<&2, desk.Rect>:
  match ch:
    case Nil{}:
      None{}
    case Con{desk.Pick{+i, +r}, +t}:
      desk.if(Maybe<&2, desk.Rect>, String.eq(i, id), u => Some{r}, u => desk.pick.of(id, t))

def desk.or.rect(m: Maybe<&2, desk.Rect>, +r: desk.Rect) -> desk.Rect:
  match m:
    case None{}:
      r
    case Some{+c}:
      c

def desk.pick.put(+id: String, +r: desk.Rect, ch: List<&2, desk.Pick>) -> List<&2, desk.Pick>:
  match ch:
    case Nil{}:
      [desk.Pick{id, r}]
    case Con{+p, +t}:
      desk.Pick{+i, _} = p
      desk.if(List<&2, desk.Pick>, String.eq(i, id), u => desk.Pick{i, r} <> t, u => p <> desk.pick.put(id, r, t))

def desk.chosen.wins(+ch: List<&2, desk.Pick>, ws: List<&2, desk.Win>) -> List<&2, desk.Win>:
  match ws:
    case Nil{}:
      []
    case Con{desk.Win{+i, +r, +o}, +t}:
      desk.Win{i, desk.or.rect(desk.pick.of(i, ch), r), o} <> desk.chosen.wins(ch, t)

# the desk with the chosen rectangles instead of the ones drawn: what is kept
def desk.with.chosen(+ch: List<&2, desk.Pick>, +d: desk.Desk) -> desk.Desk:
  desk.Desk{+ws, +c, +dw, +dh} = d
  desk.Desk{desk.chosen.wins(ch, ws), c, dw, dh}

def desk.refit.one(m: Maybe<&2, desk.Spec>, +w: F32, +h: F32, +ch: desk.Win, +x: desk.Win) -> desk.Win:
  match m:
    case Some{+s}:
      desk.Win{+i, +r, +o} = ch
      desk.if(desk.Win, desk.windows(w), u => desk.Win{i, desk.settle(w, h, s, r), o}, u => x)
    case None{}:
      x

# the desk at w x h, each window drawn from its choice and made to fit (from
# 1000 px; below, the windows keep their places)
def desk.refit.wins(+specs: List<&2, desk.Spec>, +ch: List<&2, desk.Pick>, +w: F32, +h: F32, ws: List<&2, desk.Win>) -> List<&2, desk.Win>:
  match ws:
    case Nil{}:
      []
    case Con{+x, +t}:
      desk.Win{+i, +r, +o} = x
      desk.refit.one(desk.spec.of(specs, i), w, h, desk.Win{i, desk.or.rect(desk.pick.of(i, ch), r), o}, x) <> desk.refit.wins(specs, ch, w, h, t)

def desk.refit(+specs: List<&2, desk.Spec>, +ch: List<&2, desk.Pick>, +w: F32, +h: F32, +d: desk.Desk) -> desk.Desk:
  desk.Desk{+ws, +c, _, _} = d
  desk.Desk{desk.refit.wins(specs, ch, w, h, ws), c, w, h}

def desk.chosen.release.w(+ch: List<&2, desk.Pick>, +id: String, m: Maybe<&2, desk.Win>) -> List<&2, desk.Pick>:
  match m:
    case None{}:
      ch
    case Some{desk.Win{_, +r, _}}:
      desk.pick.put(id, r, ch)

def desk.chosen.release(+ch: List<&2, desk.Pick>, +d1: desk.Desk, c: Maybe<&2, desk.Carry>) -> List<&2, desk.Pick>:
  match c:
    case None{}:
      ch
    case Some{desk.Carry{+id, _, _, _, _, _, _}}:
      desk.chosen.release.w(ch, id, desk.find(id, d1))

# a desk and what its user chose
type desk.Both is Data:
  desk.Both{+desk: desk.Desk, +chosen: List<&2, desk.Pick>}

def desk.step.chosen.h(+d: desk.Desk, +magnet: Bool, +specs: List<&2, desk.Spec>, +h: desk.Hand, +ch: List<&2, desk.Pick>) -> desk.Both:
  desk.Desk{_, +c, _, _} = d
  match h:
    case desk.Resized{+w, +hh}:
      desk.Both{desk.refit(specs, ch, w, hh, d), ch}
    case desk.Release{}:
      +d1 = desk.step(magnet, specs, desk.Release{}, d)
      desk.Both{d1, desk.chosen.release(ch, d1, c)}
    case desk.Restore{}:
      +d1 = desk.step(magnet, specs, desk.Restore{}, d)
      desk.Both{d1, desk.chosen.of(d1)}
    case other:
      desk.Both{desk.step(magnet, specs, other, d), ch}
# a hand and what was chosen: a new size draws every window from its
# choice; the window let go is chosen where it is left; Restore chooses
# the factory; every other hand chooses nothing
def desk.step.chosen(+magnet: Bool, +specs: List<&2, desk.Spec>, +h: desk.Hand, +p: desk.Both) -> desk.Both:
  desk.Both{+d, +ch} = p
  desk.step.chosen.h(d, magnet, specs, h, ch)

# ---- what is drawn ----

def desk.place.held(+dw: F32, +dh: F32, +r: desk.Rect, +o: Bool, +z: U32, c: Maybe<&2, desk.Carry>, ms: Maybe<&2, desk.Spec>) -> desk.Place:
  match c ms:
    case Some{+k} Some{+s}:
      desk.Place{desk.floating(dw, dh, s, k, r), z, o, True{}}
    case _ _:
      desk.Place{r, z, o, False{}}

def desk.place.at(+specs: List<&2, desk.Spec>, +d: desk.Desk, +id: String, +r: desk.Rect, +o: Bool, +z: U32) -> desk.Place:
  desk.Desk{_, +c, +dw, +dh} = d
  desk.if(desk.Place, desk.carry.id.is(c, id), u => desk.place.held(dw, dh, r, o, z, c, desk.spec.of(specs, id)), u => desk.Place{r, z, o, False{}})

def desk.place.go(+specs: List<&2, desk.Spec>, +d: desk.Desk, +id: String, ws: List<&2, desk.Win>, +i: U32) -> Maybe<&2, desk.Place>:
  match ws:
    case Nil{}:
      None{}
    case Con{+w, +t}:
      desk.Win{+wi, +r, +o} = w
      desk.if(Maybe<&2, desk.Place>, String.eq(wi, id), u => Some{desk.place.at(specs, d, id, r, o, (desk.zbase() + i : U32))}, u => desk.place.go(specs, d, id, t, (i + 1 : U32)))

# where a window is drawn, if it is on the desk
def desk.place(+specs: List<&2, desk.Spec>, +d: desk.Desk, +id: String) -> Maybe<&2, desk.Place>:
  desk.Desk{+ws, _, _, _} = d
  desk.place.go(specs, d, id, ws, 0)

def desk.px(+v: F32) -> String:
  F32.show(v) ++ "px"

# a window's inline style: what depends on the data (position: absolute is
# the style sheet's)
def desk.style(+p: desk.Place) -> String:
  desk.Place{desk.Rect{+x, +y, +w, +h}, +z, _, _} = p
  "left: " ++ desk.px(x) ++ "; top: " ++ desk.px(y) ++ "; width: " ++ desk.px(w) ++ "; height: " ++ desk.px(h) ++ "; z-index: " ++ U32.show(z)

# ---- saved in the browser ----

# the storage key (a new format raises the version)
def desk.key() -> String:
  "spectra.desk.v1"

def desk.json.str(+s: String) -> String:
  "\"" ++ s ++ "\""

def desk.comma(+first: Bool) -> String:
  desk.if(String, first, u => "", u => ",")

def desk.json.bool(+b: Bool) -> String:
  desk.if(String, b, u => "true", u => "false")

# code point order, as Haskell orders Text (aeson writes an object's keys so)
def desk.str.le(a: String, b: String) -> Bool:
  match a b:
    case SNil{} _:
      True{}
    case SCon{_, _} SNil{}:
      False{}
    case SCon{Chr{+x}, +xs} SCon{Chr{+y}, +ys}:
      (x < y : U32) || (U32.is_eq(x, y) && desk.str.le(xs, ys))

def desk.win.le(a: desk.Win, b: desk.Win) -> Bool:
  desk.Win{+i, _, _} = a
  desk.Win{+j, _, _} = b
  desk.str.le(i, j)

def desk.save.stack(ws: List<&2, desk.Win>, +first: Bool) -> String:
  match ws:
    case Nil{}:
      ""
    case Con{desk.Win{+i, _, _}, +t}:
      desk.comma(first) ++ desk.json.str(i) ++ desk.save.stack(t, False{})

def desk.save.wins(ws: List<&2, desk.Win>, +first: Bool) -> String:
  match ws:
    case Nil{}:
      ""
    case Con{desk.Win{+i, desk.Rect{+x, +y, +w, +h}, +o}, +t}:
      desk.comma(first) ++ desk.json.str(i) ++ ":{\"h\":" ++ F32.show(h) ++ ",\"open\":" ++ desk.json.bool(o) ++ ",\"w\":" ++ F32.show(w) ++ ",\"x\":" ++ F32.show(x) ++ ",\"y\":" ++ F32.show(y) ++ "}" ++ desk.save.wins(t, False{})

# as aeson writes it: keys in order, windows by name
# {"stack":["panel","plot"],"v":1,"wins":{"plot":{"h":..,"open":true,"w":..,"x":..,"y":..},..}}
def desk.save(+d: desk.Desk) -> String:
  desk.Desk{+ws, _, _, _} = d
  "{\"stack\":[" ++ desk.save.stack(ws, True{}) ++ "],\"v\":1,\"wins\":{" ++ desk.save.wins(List.sort(~desk.Win, ~desk.win.le, ws), True{}) ++ "}}"

type desk.Ranked is Data:
  desk.Ranked{+on: U32, +at: U32, +spec: desk.Spec}

# where a name stands in the saved stack (1 and its place), or (0, 0)
def desk.rank.go(+id: String, +s: desk.Spec, st: List<&2, String>, +i: U32) -> desk.Ranked:
  match st:
    case Nil{}:
      desk.Ranked{0, 0, s}
    case Con{+k, +t}:
      desk.if(desk.Ranked, String.eq(k, id), u => desk.Ranked{1, i, s}, u => desk.rank.go(id, s, t, (i + 1 : U32)))

def desk.ranked.le(a: desk.Ranked, b: desk.Ranked) -> Bool:
  desk.Ranked{+a1, +a2, _} = a
  desk.Ranked{+b1, +b2, _} = b
  (a1 < b1 : U32) || (U32.is_eq(a1, b1) && (a2 <= b2 : U32))

def desk.ranked(+st: List<&2, String>, specs: List<&2, desk.Spec>) -> List<&2, desk.Ranked>:
  match specs:
    case Nil{}:
      []
    case Con{+s, +t}:
      desk.Spec{+i, _, _, _, _, _, _} = s
      desk.rank.go(i, s, st, 0) <> desk.ranked(st, t)

def desk.restored.one(+dw: F32, +dh: F32, +s: desk.Spec, m: Maybe<&2, desk.Win>) -> desk.Win:
  desk.Spec{+i, _, +r, _, _, _, +o} = s
  match m:
    case Some{desk.Win{_, +sr, +so}}:
      desk.Win{i, desk.settle(dw, dh, s, sr), so}
    case None{}:
      desk.Win{i, desk.settle(dw, dh, s, r), o}

def desk.restored.wins(+dw: F32, +dh: F32, +saved: List<&2, desk.Win>, rs: List<&2, desk.Ranked>) -> List<&2, desk.Win>:
  match rs:
    case Nil{}:
      []
    case Con{desk.Ranked{_, _, +s}, +t}:
      desk.Spec{+i, _, _, _, _, _, _} = s
      desk.restored.one(dw, dh, s, desk.find.go(i, saved)) <> desk.restored.wins(dw, dh, saved, t)

# the saved desk as the page read it (None: nothing saved; Some(None): it
# did not read, or another version): each window's rectangle, whether it is
# open and the stacking order; an unknown name ignored, a missing spec from
# the factory (at the bottom of the stack); every window reachable here
def desk.restore(+specs: List<&2, desk.Spec>, +dw: F32, +dh: F32, m: Maybe<&2, Maybe<&2, desk.Saved>>) -> desk.Restored:
  match m:
    case None{}:
      desk.FromFactory{}
    case Some{None{}}:
      desk.Unfit{}
    case Some{Some{desk.Saved{+st, +ws}}}:
      desk.FromSaved{desk.Desk{desk.restored.wins(dw, dh, ws, List.sort(~desk.Ranked, ~desk.ranked.le, desk.ranked(st, specs))), None{}, dw, dh}}
