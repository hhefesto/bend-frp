import Base
import ./Web.bend as W

# A widget kit for Web.bend's views: what reflex-dom's `el`, `elClass`,
# `elAttr`, `text`, `blank`, a router's link, an input element and a
# `holdDyn` of its value are to a Reflex page, as functions that build a
# view (W.Html) and name its inputs by tags.
#
# The tags a kit's widgets fire, for an app's update to read:
#   "go:URL"     a link within the page pressed: go to URL (kit.go answers
#                the effects: the history's address, and the view port to
#                the top unless URL has a #fragment, as a Reflex router's
#                pushState and scrollToTop do)
#   "in:NAME"    an input's text changed (the input's value), or a select's
#   "do:NAME"    a button or a form's action
# kit.tag.is and kit.tag.arg read them back.
#
# Every walk over a list or a text is a tail call (a loop in JavaScript): a
# page runs in a browser, where an iPhone's stack is small.

# Building views
# --------------

def kit.t(s: String) -> W.Html:
  W.HText{s}

def kit.el(tag: String, kids: List<&2, W.Html>) -> W.Html:
  W.HNode{tag, "", [], kids}

# an element with a class (elClass)
def kit.elc(tag: String, c: String, kids: List<&2, W.Html>) -> W.Html:
  W.HNode{tag, "", [W.Prop{"class", c}], kids}

# an element with attributes (elAttr)
def kit.ela(tag: String, attrs: List<&2, W.Attr>, kids: List<&2, W.Html>) -> W.Html:
  W.HNode{tag, "", attrs, kids}

# an element known by a key: one whose key changes is built afresh (a
# page's content, when its route changes)
def kit.keyed(tag: String, key: String, attrs: List<&2, W.Attr>, kids: List<&2, W.Html>) -> W.Html:
  W.HNode{tag, key, attrs, kids}

# an element with nothing inside (elAttr t as blank)
def kit.void(tag: String, attrs: List<&2, W.Attr>) -> W.Html:
  W.HNode{tag, "", attrs, []}

# an element whose inside is ready-made HTML
def kit.raw(tag: String, attrs: List<&2, W.Attr>, html: String) -> W.Html:
  W.HRaw{tag, "", attrs, html}

def kit.at(k: String, v: String) -> W.Attr:
  W.Prop{k, v}

def kit.cls(c: String) -> W.Attr:
  W.Prop{"class", c}

def kit.id(i: String) -> W.Attr:
  W.Prop{"id", i}

def kit.style(s: String) -> W.Attr:
  W.Prop{"style", s}

# an attribute when b, else none
def kit.at.if(b: Bool, k: String, v: String) -> List<&2, W.Attr>:
  match b:
    case True{}:
      [W.Prop{k, v}]
    case False{}:
      []

# these, when b
def kit.when(b: Bool, hs: List<&2, W.Html>) -> List<&2, W.Html>:
  match b:
    case True{}:
      hs
    case False{}:
      []

# one of two, by b
def kit.pick(b: Bool, yes: W.Html, no: W.Html) -> W.Html:
  match b:
    case True{}:
      yes
    case False{}:
      no

# a list's items after another's (a loop: the first reversed onto the
# second)
def kit.rev.onto(-A: Data, xs: List<&2, A>, acc: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      kit.rev.onto(A, t, h <> acc)

def kit.cat(-A: Data, a: List<&2, A>, b: List<&2, A>) -> List<&2, A>:
  kit.rev.onto(A, kit.rev.onto(A, a, []), b)

# lists of views, one after another
def kit.cats.go(xss: List<&2, List<&2, W.Html>>, acc: List<&2, W.Html>) -> List<&2, W.Html>:
  match xss:
    case Nil{}:
      kit.rev.onto(W.Html, acc, [])
    case Con{xs, t}:
      kit.cats.go(t, kit.rev.onto(W.Html, xs, acc))

def kit.cats(xss: List<&2, List<&2, W.Html>>) -> List<&2, W.Html>:
  kit.cats.go(xss, [])

# A link within the page (a router's routeLink): an <a> with its href, whose
# click goes there by the history instead of loading the page again
def kit.link(attrs: List<&2, W.Attr>, +url: String, kids: List<&2, W.Html>) -> W.Html:
  W.HNode{"a", "", kit.cat(W.Attr, attrs, [W.Prop{"href", url}, W.OnStop{"click", "go:" ++ url}]), kids}

# A link out of the page (a new load, or another site)
def kit.href(attrs: List<&2, W.Attr>, url: String, kids: List<&2, W.Html>) -> W.Html:
  W.HNode{"a", "", kit.cat(W.Attr, attrs, [W.Prop{"href", url}]), kids}

# A button that fires "do:NAME" (type="button", so it submits no form)
def kit.button(attrs: List<&2, W.Attr>, +name: String, kids: List<&2, W.Html>) -> W.Html:
  W.HNode{"button", "", kit.cat(W.Attr, attrs, [W.Prop{"type", "button"}, W.On{"click", "do:" ++ name}]), kids}

# An element that fires "do:NAME" when clicked
def kit.clicks(tag: String, attrs: List<&2, W.Attr>, +name: String, kids: List<&2, W.Html>) -> W.Html:
  W.HNode{tag, "", kit.cat(W.Attr, attrs, [W.On{"click", "do:" ++ name}]), kids}

# A text box whose text is kept under NAME ("in:NAME" at each change); its
# value is the app's (the text kept), so a page drawn again keeps it
def kit.input(attrs: List<&2, W.Attr>, +name: String, value: String) -> W.Html:
  W.HNode{"input", "", kit.cat(W.Attr, attrs, [W.Prop{"value", value}, W.On{"input", "in:" ++ name}]), []}

# the same, and Enter fires "do:ACT"
def kit.input.enter(attrs: List<&2, W.Attr>, +name: String, value: String, +act: String) -> W.Html:
  W.HNode{"input", "", kit.cat(W.Attr, attrs, [W.Prop{"value", value}, W.On{"input", "in:" ++ name}, W.OnKey{"Enter", "do:" ++ act}]), []}

def kit.textarea(attrs: List<&2, W.Attr>, +name: String, value: String) -> W.Html:
  W.HNode{"textarea", "", kit.cat(W.Attr, attrs, [W.Prop{"value", value}, W.On{"input", "in:" ++ name}]), []}

# A select whose choice is kept under NAME ("in:NAME" at each change):
# options (value, label), the chosen one's value
type kit.Opt is Data:
  kit.Opt{+value: String, +label: String}

def kit.options(os: List<&2, kit.Opt>, +chosen: String, acc: List<&2, W.Html>) -> List<&2, W.Html>:
  match os:
    case Nil{}:
      kit.rev.onto(W.Html, acc, [])
    case Con{kit.Opt{+v, l}, t}:
      kit.options(t, chosen, W.HNode{"option", "", kit.cat(W.Attr, [W.Prop{"value", v}], kit.at.if(String.eq(v, chosen), "selected", "selected")), [W.HText{l}]} <> acc)

def kit.select(attrs: List<&2, W.Attr>, +name: String, os: List<&2, kit.Opt>, +chosen: String) -> W.Html:
  W.HNode{"select", "", kit.cat(W.Attr, attrs, [W.Prop{"value", chosen}, W.On{"change", "in:" ++ name}]), kit.options(os, chosen, [])}

def kit.flag(b: Bool) -> String:
  match b:
    case True{}:
      "checked"
    case False{}:
      ""

# A check box that fires "do:NAME" at each change (the app keeps whether it
# is checked, and flips it then)
def kit.check(attrs: List<&2, W.Attr>, +name: String, on: Bool) -> W.Html:
  W.HNode{"input", "", kit.cat(W.Attr, attrs, [W.Prop{"type", "checkbox"}, W.Prop{"checked", kit.flag(on)}, W.On{"change", "do:" ++ name}]), []}

# Tags
# ----

# whether tag begins with p
def kit.tag.is(+tag: String, +p: String) -> Bool:
  String.starts_with(tag, p)

# what follows p in tag
def kit.tag.arg(+tag: String, +p: String) -> String:
  String.drop(tag, String.length(p))

# whether a text has c in it (a loop over all of it)
def kit.has.c.go(s: String, +c: U32, seen: Bool) -> Bool:
  match s:
    case SNil{}:
      seen
    case SCon{Chr{+x}, t}:
      kit.has.c.go(t, c, seen || U32.is_eq(x, c))

def kit.has.c(s: String, +c: U32) -> Bool:
  kit.has.c.go(s, c, False{})

# What a link's press does: the address into the history (Route inputs
# follow), and the view port to the top, unless the address names a
# #fragment, which the page then scrolls to itself (a Reflex router's
# pushState, and the scrollToTop a plain navigation does)
def kit.go.at(frag: Bool, +url: String) -> List<&2, W.Effect>:
  match frag:
    case True{}:
      [W.Navigate{url}]
    case False{}:
      [W.Navigate{url}, W.ScrollTo{0.0, False{}}]

def kit.go(+url: String) -> List<&2, W.Effect>:
  kit.go.at(kit.has.c(url, 35), url)

# Keeping texts by name
# ---------------------

# A name's text (a form's fields, a page's flags)
type kit.Kv is Data:
  kit.Kv{+k: String, +v: String}

def kit.get.at(hit: Bool, +v: String, more: Unit -> String) -> String:
  match hit:
    case True{}:
      v
    case False{}:
      more(Unit{})

# the text kept under k, or ""
def kit.get(kvs: List<&2, kit.Kv>, +k: String) -> String:
  match kvs:
    case Nil{}:
      ""
    case Con{kit.Kv{+k2, +v}, t}:
      kit.get.at(String.eq(k, k2), v, u => kit.get(t, k))

def kit.has.at(hit: Bool, more: Unit -> Bool) -> Bool:
  match hit:
    case True{}:
      True{}
    case False{}:
      more(Unit{})

# whether a text is kept under k
def kit.has(kvs: List<&2, kit.Kv>, +k: String) -> Bool:
  match kvs:
    case Nil{}:
      False{}
    case Con{kit.Kv{+k2, v}, t}:
      kit.has.at(String.eq(k, k2), u => kit.has(t, k))

def kit.del.go(kvs: List<&2, kit.Kv>, +k: String, +acc: List<&2, kit.Kv>) -> List<&2, kit.Kv>:
  match kvs:
    case Nil{}:
      acc
    case Con{kit.Kv{+k2, +v}, t}:
      kit.del.go(t, k, Bool.pick(List<&2, kit.Kv>, String.eq(k, k2), acc, kit.Kv{k2, v} <> acc))

# kvs without k
def kit.del(kvs: List<&2, kit.Kv>, +k: String) -> List<&2, kit.Kv>:
  kit.del.go(kvs, k, [])

# v kept under k (in place of what was)
def kit.set(kvs: List<&2, kit.Kv>, +k: String, v: String) -> List<&2, kit.Kv>:
  kit.Kv{k, v} <> kit.del(kvs, k)

# whether the flag k is on ("1")
def kit.on(kvs: List<&2, kit.Kv>, +k: String) -> Bool:
  String.eq(kit.get(kvs, k), "1")

def kit.bit(b: Bool) -> String:
  match b:
    case True{}:
      "1"
    case False{}:
      ""

# the flag k flipped
def kit.flip(+kvs: List<&2, kit.Kv>, +k: String) -> List<&2, kit.Kv>:
  kit.set(kvs, k, kit.bit(Bool.not(kit.on(kvs, k))))

# a text backwards, onto acc (a loop)
def kit.srev(s: String, acc: String) -> String:
  match s:
    case SNil{}:
      acc
    case SCon{c, t}:
      kit.srev(t, SCon{c, acc})

# Cookies
# -------

# A cookie's value in a document's cookie text ("a=1; b=2"), as
# Client.lookupCookie reads it: the pieces between ";", trimmed, each its
# name before the first "=" and its value after; the first of that name
def kit.trim.l(s: String) -> String:
  match s:
    case SCon{Chr{32}, t}:
      kit.trim.l(t)
    case x:
      x

def kit.trim(s: String) -> String:
  kit.srev(kit.trim.l(kit.srev(kit.trim.l(s), "")), "")

type kit.Ck is Data:
  kit.Ck{+cur: String, +acc: List<&2, String>}

def kit.ck.step(semi: Bool, +x: U32, st: kit.Ck) -> kit.Ck:
  match semi st:
    case True{} kit.Ck{cur, acc}:
      kit.Ck{"", kit.srev(cur, "") <> acc}
    case False{} kit.Ck{cur, acc}:
      kit.Ck{SCon{Chr{x}, cur}, acc}

def kit.ck.end(st: kit.Ck) -> List<&2, String>:
  match st:
    case kit.Ck{cur, acc}:
      kit.rev.onto(String, kit.srev(cur, "") <> acc, [])

def kit.ck.go(s: String, st: kit.Ck) -> List<&2, String>:
  match s:
    case SNil{}:
      kit.ck.end(st)
    case SCon{Chr{+x}, t}:
      kit.ck.go(t, kit.ck.step(U32.is_eq(x, 59), x, st))

def kit.ck.find.at(hit: Bool, +v: String, more: Unit -> Maybe<&2, String>) -> Maybe<&2, String>:
  match hit:
    case True{}:
      Some{v}
    case False{}:
      more(Unit{})

def kit.ck.one(+p: String, +name: String, more: Unit -> Maybe<&2, String>) -> Maybe<&2, String>:
  kit.ck.find.at(String.starts_with(p, name ++ "="), String.drop(p, Nat.add(String.length(name), 1n)), more)


def kit.ck.find(ps: List<&2, String>, +name: String) -> Maybe<&2, String>:
  match ps:
    case Nil{}:
      None{}
    case Con{p, t}:
      kit.ck.one(kit.trim(p), name, u => kit.ck.find(t, name))

def kit.cookie(s: String, +name: String) -> Maybe<&2, String>:
  kit.ck.find(kit.ck.go(s, kit.Ck{"", []}), name)

# The CSS selector of the element with this id, whatever its characters
# (getElementById's element): an attribute selector, the id a CSS string
# (`"` and `\` escaped, a line break as `\a `)
def kit.sel.id.go(s: String, acc: String) -> String:
  match s:
    case SNil{}:
      acc
    case SCon{Chr{34}, t}:
      kit.sel.id.go(t, SCon{Chr{34}, SCon{Chr{92}, acc}})
    case SCon{Chr{92}, t}:
      kit.sel.id.go(t, SCon{Chr{92}, SCon{Chr{92}, acc}})
    case SCon{Chr{10}, t}:
      kit.sel.id.go(t, SCon{Chr{32}, SCon{Chr{97}, SCon{Chr{92}, acc}}})
    case SCon{c, t}:
      kit.sel.id.go(t, SCon{c, acc})

def kit.sel.id(s: String) -> String:
  "[id=\"" ++ kit.srev(kit.sel.id.go(s, ""), "\"]")

# The page scrolled to the element a fragment names (its top at the view's
# top, as scrollIntoView(true)), if there is a fragment
def kit.frag(+hash: String) -> List<&2, W.Effect>:
  match hash:
    case SNil{}:
      []
    case h:
      [W.ScrollInto{kit.sel.id(h), "start"}]

# Images
# ------

def kit.srcset.one(+base: String, +ext: String, +w: U32) -> String:
  base ++ "-" ++ U32.show(w) ++ "." ++ ext ++ " " ++ U32.show(w) ++ "w"

def kit.srcset.sep(first: Bool) -> String:
  match first:
    case True{}:
      ""
    case False{}:
      ", "

def kit.srcset.go(+base: String, +ext: String, ws: List<&2, U32>, +acc: String) -> String:
  match ws:
    case Nil{}:
      acc
    case Con{+w, t}:
      kit.srcset.go(base, ext, t, acc ++ kit.srcset.sep(String.eq(acc, "")) ++ kit.srcset.one(base, ext, w))

# An image's srcset: the file at each width W as base-W.ext ("img/a-480.webp
# 480w, img/a-960.webp 960w")
def kit.srcset(+base: String, +ext: String, ws: List<&2, U32>) -> String:
  kit.srcset.go(base, ext, ws, "")

def kit.last.u32(ws: List<&2, U32>, +d: U32) -> U32:
  match ws:
    case Nil{}:
      d
    case Con{+w, t}:
      kit.last.u32(t, w)

def kit.img.load(eager: Bool) -> List<&2, W.Attr>:
  match eager:
    case True{}:
      [W.Prop{"fetchpriority", "high"}, W.Prop{"decoding", "async"}]
    case False{}:
      [W.Prop{"loading", "lazy"}, W.Prop{"decoding", "async"}]

# A responsive image: an <img> of the file base-W.ext at each width W of
# ws (the last, the largest, as its src), shown as wide as sizes says, its
# own width and height given (w x h: the page keeps its place before it
# loads, no layout shift), its alt text; it waits until it is near the
# view (loading lazy) unless eager, an image of the first view (fetched
# first). src comes last, so the browser has srcset, sizes and loading
# before it fetches anything.
def kit.img(+base: String, +ext: String, +w: U32, +h: U32, +ws: List<&2, U32>, +sizes: String, +alt: String, eager: Bool, attrs: List<&2, W.Attr>) -> W.Html:
  W.HNode{"img", "", kit.cat(W.Attr, attrs, kit.cat(W.Attr, kit.img.load(eager),
    [W.Prop{"sizes", sizes}, W.Prop{"srcset", kit.srcset(base, ext, ws)}, W.Prop{"width", U32.show(w)},
     W.Prop{"height", U32.show(h)}, W.Prop{"alt", alt}, W.Prop{"src", base ++ "-" ++ U32.show(kit.last.u32(ws, w)) ++ "." ++ ext}])), []}
