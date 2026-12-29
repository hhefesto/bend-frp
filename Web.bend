import Base
import ./Frp.bend as F

# The web layer: an app means Event<Input> -> Behavior<View>, and its running
# form is a machine from an input to a view and the effects to do. A view is
# data: runtime.js compares it with the last one and patches the DOM.

# What the page tells the app: which handler fired (handlers are named by
# data, not closures), when, and what it carries (see runtime.js).
type Input is Data:
  Input{+at: F.Time, +tag: String, +value: String}

# An input's time, from the last input's and a reading of the page's clock
# (Time.from_clock): after the last, so inputs come in time order and no two
# share a time (LAWS.bend, time_after). runtime.js calls it for every input.
def stamp(+last: F.Time, s: U32, ms: U32, sub: U32) -> F.Time:
  F.Time.after(last, F.Time.from_clock(s, ms, sub))

# Routing
# -------

# The segments of an address's path, what a Route answers ready to match on:
# "/notes/7?x=1#top" is ["notes", "7"]; empty segments are left out.
def path.close(cur: String, acc: List<&2, String>) -> List<&2, String>:
  match cur:
    case SNil{}:
      acc
    case SCon{c, rest}:
      String.reverse(SCon{c, rest}) <> acc

def path.pick(slash: Bool, stop: Bool, +x: U32, cur: String, acc: List<&2, String>,
              more: String -> List<&2, String> -> List<&2, String>) -> List<&2, String>:
  match slash stop:
    case True{} _:
      more("", path.close(cur, acc))
    case False{} True{}:
      List.reverse(&2, String, path.close(cur, acc))
    case False{} False{}:
      more(SCon{Chr{x}, cur}, acc)

def path.go(s: String, cur: String, acc: List<&2, String>) -> List<&2, String>:
  match s:
    case SNil{}:
      List.reverse(&2, String, path.close(cur, acc))
    case SCon{Chr{+x}, rest}:
      path.pick(U32.is_eq(x, 47), U32.is_eq(x, 63) || U32.is_eq(x, 35), x, cur, acc, c => a => path.go(rest, c, a))

def path(s: String) -> List<&2, String>:
  path.go(s, "", [])

type Attr is Data:
  # An attribute, or the property of that name for value, checked, selected
  # (a flag: "" and "false" are off). disabled is the attribute as given,
  # taken off for "" and "false".
  Prop{+name: String, +value: String}
  # An attribute set once, as the element is made: the page's own scripts may
  # change it afterwards.
  Once{+name: String, +value: String}
  # When `event` happens here, an Input with this tag.
  On{+event: String, +tag: String}
  # The same, and the browser's default action does not happen.
  OnStop{+event: String, +tag: String}
  # This key, as runtime.js writes keys (`Enter`, `S-Enter`, `C-s`), stopped
  # and told; other keys go on as usual.
  OnKey{+key: String, +tag: String}
  # On an HRaw only, inside its ready-made HTML: this HTML put at the end of
  # the element with this id (what a page's script used to add to HTML it did
  # not make: a question's answers under it in a message).
  Graft{+id: String, +html: String}
  # On an HRaw only, inside its ready-made HTML: these classes (separated by
  # spaces) added to the element with this id, besides its own.
  Mark{+id: String, +cls: String}

type Html is Data:
  HText{+s: String}
  # Children compare by place (Web.bend's diff): one whose tag or key changed
  # is built afresh.
  HNode{+tag: String, +key: String, +attrs: List<&2, Attr>, +kids: List<&2, Html>}
  # An element whose inside is ready-made HTML.
  HRaw{+tag: String, +key: String, +attrs: List<&2, Attr>, +html: String}

# A request's header: its name and value; or (FromCookie) its value the
# cookie's of that name (in document.cookie, read as Kit.bend's kit.cookie
# reads it) at the moment the request goes, and no such header when there
# is no such cookie. A double-submit token (servant-auth's XSRF-TOKEN) is
# this: a server may set it afresh with any answer, an image's included, so
# one read earlier may no longer be the one the request's cookies carry.
type Header is Data:
  Header{+name: String, +value: String}
  FromCookie{+name: String, +cookie: String}

# The files of a Parts form: the first file the first element sel matches
# has chosen, as the part name (OneFile); or every file it has chosen, in
# the order chosen, each as name and its place (name0, name1, ...:
# EachFile). An input with none chosen adds nothing.
type Part is Data:
  OneFile{+name: String, +sel: String}
  EachFile{+name: String, +sel: String}
  # a file kept by handle (QFiles), as the part name: one no input holds
  # any longer (its input emptied or drawn again, a file dropped or
  # pasted); a handle forgotten or never given adds nothing
  Kept{+name: String, +file: U32}
  # a file made of this text (UTF-8), named file, of the type kind: a
  # document the page holds sent as if it had been chosen
  Made{+name: String, +file: String, +kind: String, +text: String}

# What the app asks of the world: each answer comes back as an Input.
type Effect is Data:
  # A request. The answer is Input{tag, the body}; tag ++ ":failed" when it did
  # not arrive or its status was not 2xx.
  Http{+tag: String, +method: String, +url: String, +body: String}
  # A request with headers of its own (a session's token, a Content-Type: none
  # is added), answered whatever its status: Input{tag, fields [status,
  # body]}, which W.reply reads back; status 0 when no answer came (the
  # network, the page going), the body then the browser's words for why.
  Fetch{+tag: String, +method: String, +url: String, +headers: List<&2, Header>, +body: String}
  # A Fetch whose answer also carries the headers of the response named in
  # want, each its value ("" when the response has none, or the browser
  # does not show it, or no answer came): Input{tag, fields [status, body,
  # value...]}, which W.replied reads back (W.reply reads a Fetch's only).
  Fetched{+tag: String, +method: String, +url: String, +headers: List<&2, Header>, +body: String, +want: List<&2, String>}
  # A form sent as a browser's form is (multipart/form-data, its type and
  # boundary the browser's own, so headers name no Content-Type): the
  # fields, each a Header (its name and text; a FromCookie's text the
  # cookie's as it goes), then the file the first element sel matches has
  # chosen (a file input's first) as the part named part, under the file's
  # own name. Answered as a Fetch is; when sel has no file chosen nothing
  # is sent, and the answer is status 0, the body "no file".
  Form{+tag: String, +method: String, +url: String, +headers: List<&2, Header>, +fields: List<&2, Header>, +part: String, +sel: String}
  # A Form of every file the first element sel matches has chosen (a file
  # input with `multiple`), in the order chosen: the first under the part
  # named first, each one after it under rest and its place among those
  # after (rest0, rest1, ...); with first "", every one under rest and its
  # place from 0. Answered as a Form is (status 0, "no file", when none is
  # chosen).
  Forms{+tag: String, +method: String, +url: String, +headers: List<&2, Header>, +fields: List<&2, Header>, +first: String, +rest: String, +sel: String}
  # A form of the files several file inputs have chosen, the fields first
  # and then each Part's files in the order given (a list file, a
  # spectrum's data files, an optional one), as reflex-dom's postForms of
  # one map of files from several inputs. Answered as a Fetch is; it is
  # sent whatever is chosen (the app asks QProp{sel, "value"} first when
  # a file is required: "" for none).
  Parts{+tag: String, +method: String, +url: String, +headers: List<&2, Header>, +fields: List<&2, Header>, +parts: List<&2, Part>}
  # This text offered as a file to save, under this name and type
  # ("text/csv", "image/svg+xml"): what a page's "Download" link to text it
  # made does.
  Download{+name: String, +kind: String, +text: String}
  # The first SVG element sel matches, as it shows, drawn on white at its
  # viewBox's size (else its own) times scale and offered as a PNG file
  # named name; nothing when none matches or it cannot be drawn (an SVG
  # with HTML inside, a foreignObject, taints the canvas: no PNG).
  SvgPng{+sel: String, +name: String, +scale: F32}
  # The first SVG element sel matches as a file that stands alone (a
  # figure's export): a copy of it with what is hidden in it left out
  # ([visibility="hidden"], .hidden), the page's CSS rules that match
  # inside it written into a <style> of its own, on white paper, its
  # viewBox's size (else its own) as its width and height; scale 0: that
  # SVG, an XML header first, offered as name; else a PNG of it drawn at
  # scale times that size. Nothing when none matches.
  SvgFile{+sel: String, +name: String, +scale: U32}
  # This text to the clipboard, as a page's "Copy" button puts it there:
  # through the Clipboard API in a secure context, else (a page served
  # over plain http on a LAN) through a hidden textarea's copy command.
  # Sent from a click's step, which runs while the browser dispatches the
  # click, as a browser asks of a page that writes the clipboard.
  Clip{+text: String}
  # The clipboard's text, read through the Clipboard API (a secure context,
  # and the browser's leave): Input{tag, fields: 200 and the text}, read as
  # a Fetch's answer (reply); 0 and "" when the page may not read it.
  ClipRead{+tag: String}
  # An Input with this tag after ms milliseconds.
  After{+tag: String, +ms: U32}
  # The keyboard's focus to the element with this id. (Not Focus: Bend
  # 2.0.40's Base has a constructor of that name, its window-focus event,
  # and a constructor's name is the whole program's.)
  FocusId{+id: String}
  # A function of the page's own (window.bendFrp[name]), with a string; its
  # answer, if it returns a string, comes back as Input{tag, it}.
  Host{+tag: String, +name: String, +arg: String}
  # A WebSocket to url (a path is the page's own site: /live is
  # ws://site/live, or wss:// under https), known by tag: Input{tag ++
  # ":open", ""} once it opens,
  # Input{tag, the message} for each message, Input{tag ++ ":closed", ""} once
  # it closes.
  WsOpen{+tag: String, +url: String}
  # A message on the socket known by tag.
  WsSend{+tag: String, +data: String}
  WsClose{+tag: String}
  # The page's address (path, query and fragment): Input{tag, it} now, and
  # again each time it changes (back, forward, or Navigate).
  Route{+tag: String}
  # Go to url in the page's history (pushState), and tell each Route.
  Navigate{+url: String}
  # The browser's storage for this site (localStorage): keep value under key;
  # Input{tag, the value kept under key, or ""}; forget key. A browser that
  # refuses the site its storage keeps nothing: a StoreGet answers "" all
  # the same (an app may wait on it to start).
  StoreSet{+key: String, +value: String}
  StoreGet{+tag: String, +key: String}
  StoreDel{+key: String}
  # The browser itself ("The browser", below). A Measure, a Confirm and the
  # answers they give are done at once, before the browser draws again and
  # while an event that began them is still being dispatched, so an app can
  # read the page, decide, and act within one event: keep the view still as
  # the page changes, stop an event's default, open a tab a tap asked for.
  # Reading the page: Input{tag, fields}, the queries' answers (`fields`).
  Measure{+tag: String, +qs: List<&2, Query>}
  # Each time event happens at src: Input{tag, fields}, the queries' answers
  # as it happens (QEvent, QTarget, QFiles, QData read the event). passive:
  # it may not stop the event's default; capture: before the target's own
  # handlers; frame: at most one a display frame, read as the frame begins
  # (then the event's own queries answer nothing). A second Listen with a
  # tag replaces the first.
  Listen{+tag: String, +src: Src, +event: String, +passive: Bool, +capture: Bool, +frame: Bool, +qs: List<&2, Query>}
  Unlisten{+tag: String}
  # The elements sel matches (again after each redraw, if they changed):
  # Input{tag, fields} as one changes size (WResize), or comes within the
  # margin of the view port (WNear).
  Observe{+tag: String, +watch: Watch, +sel: String, +qs: List<&2, Query>}
  # Input{tag, ""} as the next display frame begins (one, however many asked).
  Frame{+tag: String}
  # While the event that began this input is dispatched: its default stopped;
  # its propagation stopped; a field of it set ("dataTransfer.dropEffect").
  Prevent{}
  NoBubble{}
  EventSet{+path: String, +value: String}
  # The view port: scrolled to y (smoothly or at once), by dy, or to show the
  # first element sel matches (block: "nearest", "start", ...).
  ScrollTo{+y: F32, +smooth: Bool}
  ScrollBy{+dy: F32}
  ScrollInto{+sel: String, +block: String}
  # What the view leaves alone (Once, or not in the view): a CSS property on
  # the page's root ("--kb"); a class on, or off, every element sel matches;
  # a class taken off and put on again (its animation plays again); a style;
  # a property ("value", "hidden", "textContent"; "true" and "false" for a
  # flag); an attribute of every element sel matches (an SVG shape's
  # "points" or "d", which are no properties: one the view does not write,
  # or it writes it again at its next change); the caret just after the
  # text before (in a box); a click.
  SetVar{+name: String, +value: String}
  SetClass{+sel: String, +cls: String, +on: Bool}
  Replay{+sel: String, +cls: String}
  SetStyle{+sel: String, +name: String, +value: String}
  SetProp{+sel: String, +name: String, +value: String}
  SetAttr{+sel: String, +name: String, +value: String}
  # Every element sel matches that is open (a <details>, a <dialog>) and
  # does not hold the target of the event this input began with, shut (its
  # open off): menus shut by a press elsewhere, from a Listen on the
  # document's mousedown as it captures. Outside an event, every one.
  Shut{+sel: String}
  # Every form field inside the elements sel matches but the one with the
  # caret set back to what the view says: a box's text, a check box's
  # check, a select's choice, as a view built again would have them (a
  # field the user changed and the app did not take shows the app's again;
  # the box being typed in keeps its text, while a check box, a radio or a
  # select that has the focus after a click is set back like the others).
  # A field the view gives no value or check is left alone.
  Resync{+sel: String}
  Caret{+sel: String, +before: String}
  Click{+sel: String}
  # In the first box sel matches (an input, a textarea), its text from from
  # to to replaced with text as typing would replace it (the box focused,
  # that span selected, then document.execCommand("insertText"): the box's
  # own undo takes it back, and its input event fires), then the result's
  # span from start to end selected. Offsets count as the browser counts a
  # box's text and its selection (QProp's "selectionStart"): in UTF-16
  # units, where a character past U+FFFF takes two.
  Insert{+sel: String, +from: U32, +to: U32, +text: String, +start: U32, +end: U32}
  # A new tab (a browser opens one only within a tap's or a key's event); the
  # page loaded again; a question with OK and Cancel: Input{tag, "yes" or "no"}.
  Open{+url: String}
  Reload{}
  Confirm{+tag: String, +text: String}
  # A question with a box, starting from value (the browser's prompt), done
  # at once as a Confirm is: Input{tag, fields: 1 and the text typed}, or 0
  # and "" when it was dismissed (read as a Fetch's answer: reply).
  Prompt{+tag: String, +text: String, +value: String}
  # Input{tag, value} made at once, stepped right after this input (within
  # the same event, so a Prevent there still counts): a question of the
  # page's own answering on the app's behalf, as a Confirm would.
  Send{+tag: String, +value: String}
  # The page goes to url, as a link followed (location.assign): another
  # page, or a mailto: or tel: link the app wrote (a form sent as an email
  # the reader's mail app opens with its fields filled in; the page stays).
  Visit{+url: String}
  # Files (from QFiles): posted as they are (Input{tag, fields: status, body};
  # status 0: nothing came back, the body then says why); read as an image
  # (Input{tag, fields: 1, width, height}, or 0 if it cannot be); drawn again
  # w x h on bg as kind ("image/jpeg") at quality (Input{tag, fields: 1, the new file, its
  # size}, or 0); read whole as a data: URL (Input{tag, fields: 1, the URL},
  # or 0 and ""); forgotten.
  Upload{+tag: String, +url: String, +file: U32}
  Decode{+tag: String, +file: U32}
  ReadUrl{+tag: String, +file: U32}
  # A file read whole as text: as UTF-8 (a byte order mark dropped) when it
  # is, else as Windows-1252: Input{tag, fields: 1, the text, "utf-8" or
  # "windows-1252"}; 0, why, and "" when it cannot be read (read as a
  # Fetched's answer: replied, the encoding its first header).
  ReadText{+tag: String, +file: U32}
  Redraw{+tag: String, +file: U32, +w: U32, +h: U32, +kind: String, +quality: F32, +bg: String}
  Forget{+file: U32}
  # What fails in runtime.js (an input dropped, a redraw, an effect) as
  # Input{tag, what}; if that input fails too, the text in the first element
  # sel matches, shown.
  Fails{+tag: String, +sel: String}

# What runtime.js reads of the page for a Measure, a Listen or an Observe.
# Each answers a fixed number of fields (`fields`, below), all of them even
# when nothing is found, but QBoxes and QFiles, which answer a count first;
# the rd.* readers take them in order. Lengths are CSS pixels, against the
# view port (an element's top is 0 at the top of what shows).
type Query is Data:
  # the window: its scroll, height and width, the page's whole height, the
  # visual viewport's top and height (0 0 where there is none), and where
  # fixed things end (the layout viewport's bottom): rd.win
  QWin{}
  # the first element sel matches: found, top, bottom, height, width, hidden
  # (its `hidden` property): rd.box
  QBox{+sel: String}
  # every element sel matches, in order: how many, then each one's id, top
  # and bottom: rd.boxes
  QBoxes{+sel: String}
  # a property of the first element sel matches ("value", "scrollHeight",
  # "textContent"): found, it: rd.prop
  QProp{+sel: String, +name: String}
  # a CSS property's computed value on the page's root ("--end-room"): rd.str
  QStyle{+name: String}
  # the element with the focus: its tag, its type, its id, whether its text
  # is editable in place: rd.focus
  QFocus{}
  # in a Listen, a field of the event by its path ("key", "altKey",
  # "touches.0.clientY", "dataTransfer.types"; a flag as 1 or 0, a list as
  # its items with spaces): rd.str
  QEvent{+path: String}
  # in a Listen, the nearest of the event's target and those around it that
  # sel matches: found, its attribute attr ("": its id), then the target's
  # own tag and id: rd.target
  QTarget{+sel: String, +attr: String}
  # in a Listen, the files the event carries (a file input's, a paste's, a
  # drop's), kept by runtime.js until Forget: how many, then each one's
  # handle, name, type and size: rd.files
  QFiles{}
  # in a Listen, the event's data of a type (a paste's or a drop's
  # "text/plain"): rd.str
  QData{+kind: String}
  # an instant (an ISO date; "": now) in the browser's own zone and words:
  # found, its day (two instants on one day give one), its hour and minute,
  # its month and day, all of it: rd.local
  QLocal{+iso: String}
  # the page's address: its origin, path, query and fragment: rd.place
  QPlace{}
  # the wall clock (Date.now(), which an input's time is not: that one is
  # the page's own clock, from when it was opened): whole seconds since
  # 1970-01-01 UTC and the milliseconds past them, for a countdown to a
  # date: rd.clock
  QClock{}
  # whether the page may use the clipboard, to write and to read (a secure
  # context whose navigator.clipboard has writeText and readText: what Clip
  # tries first and ClipRead needs): "1" or "0": rd.str
  QClip{}
  # in a Listen, the event's point (clientX, clientY) in the user units of
  # the first SVG element sel matches, through the inverse of its screen
  # transform (its viewBox, its scale and letterboxing, a CSS transform):
  # found, x, y: rd.svgpt
  QSvgPt{+sel: String}
  # the same point, through an SVGPoint of the svg's own (createSVGPoint,
  # as reflex-dom's and ghcjs-dom's clients take it; else a DOMPoint), and
  # not rounded: x and y as JavaScript writes the numbers (the shortest
  # digits that read back to the same Double), for an app to read as
  # Doubles where a gesture's point must be the one another client gets:
  # found, x, y: rd.svgat
  QSvgAt{+sel: String}

# Where a Listen listens.
type Src is Data:
  SWin{}
  SDoc{}
  # the visual viewport (what shows of the page: a keyboard shrinks it)
  SView{}

type Watch is Data:
  WResize{}
  # a margin as CSS gives one ("1200px 0px 0px 0px")
  WNear{+margin: String}

type Out is Data:
  Out{+view: Html, +effects: List<&2, Effect>}
  # The view as it was (app.keep's Keep): runtime.js draws nothing.
  Same{+effects: List<&2, Effect>}

# An app from its fold and its view: the view is a function of the state alone,
# so what a page shows depends only on the inputs so far.
def app.out(~S: Data, ~view: S -> Html, s: S & List<&2, Effect>) -> S & Out:
  (+t, fx) = s
  (t, Out{view(t), fx})

def app.step(~S: Data, ~update: S -> Input -> S & List<&2, Effect>, ~view: S -> Html, s: S, i: Input) -> S & Out:
  app.out(~S, ~view, update(s, i))

def app(~S: Data, ~update: S -> Input -> S & List<&2, Effect>, ~view: S -> Html, +s: S) -> F.Run<S, Input, Out>:
  F.Run{s, t => i => app.step(~S, ~update, ~view, t, i)}

# What a step of app.keep does besides its state: its effects, and whether
# what the page shows may have changed (Draw), or not (Keep: the view of the
# new state is the view of the old one, as for an input that only moves the
# view port or reads the page). A Keep costs no view and no diff.
type Next is Data:
  Draw{+effects: List<&2, Effect>}
  Keep{+effects: List<&2, Effect>}

def app.keep.out(~S: Data, ~view: S -> Html, s: S & Next) -> S & Out:
  (+t, n) = s
  match n:
    case Draw{fx}:
      (t, Out{view(t), fx})
    case Keep{fx}:
      (t, Same{fx})

def app.keep.step(~S: Data, ~update: S -> Input -> S & Next, ~view: S -> Html, s: S, i: Input) -> S & Out:
  app.keep.out(~S, ~view, update(s, i))

# What the page shows after an output: a new view, or the one it showed.
# LAWS.bend (page_keep): when a Keep's view is the old one's, the page
# shows the new state's view, as app's does.
def shown(+was: Html, o: Out) -> Html:
  match o:
    case Out{v, fx}:
      v
    case Same{fx}:
      was

# Building views
# --------------

def el(tag: String, attrs: List<&2, Attr>, kids: List<&2, Html>) -> Html:
  HNode{tag, "", attrs, kids}

def keyed(tag: String, key: String, attrs: List<&2, Attr>, kids: List<&2, Html>) -> Html:
  HNode{tag, key, attrs, kids}

def text(s: String) -> Html:
  HText{s}

def cls(c: String) -> Attr:
  Prop{"class", c}

# The page's diff
# ---------------

# What diff says to do to one node of a page to make the last view the new
# one. runtime.js does each edit with a DOM call or two.
type Edit is Data:
  # Nothing changed.
  EKeep{}
  # Build this node in the old one's place.
  ESwap{+node: Html}
  # A text node's new text.
  EText{+s: String}
  # The same element: its new attributes (None: unchanged), and its children's
  # edits.
  ENode{+attrs: Maybe<&2, List<&2, Attr>>, +kids: List<&2, Kid>}
  # The same ready-made element: its new attributes and inside, where changed.
  ERaw{+attrs: Maybe<&2, List<&2, Attr>>, +html: Maybe<&2, String>}

# Children compare by place: the edits of those in both, in order, then the
# old ones left removed or the new ones left added at the end.
type Kid is Data:
  KSame{+edit: Edit}
  KDrop{}
  KAdd{+node: Html}

# Equality of strings and attributes, code by code. A tail call, so a loop:
# its depth does not grow with the strings (a page's ready-made HTML runs to
# tens of thousands of codes, past what an iPhone's JavaScript stack holds
# when each code is a frame), and it stops at the first two codes that
# differ (ok: the codes so far were equal).
def str.eq.go(a: String, b: String, ok: Bool) -> Bool:
  match a b ok:
    case SNil{} SNil{} o:
      o
    case SCon{Chr{x}, as} SCon{Chr{y}, bs} True{}:
      str.eq.go(as, bs, U32.is_eq(x, y))
    case x y o:
      False{}

def str.eq(a: String, b: String) -> Bool:
  str.eq.go(a, b, True{})

# An attribute as three parts: which kind it is, and its two strings; made
# back from them.
def attr.kind(a: Attr) -> U32:
  match a:
    case Prop{n, v}:
      0
    case Once{n, v}:
      1
    case On{n, v}:
      2
    case OnStop{n, v}:
      3
    case OnKey{n, v}:
      4
    case Graft{n, v}:
      5
    case Mark{n, v}:
      6

def attr.fst(a: Attr) -> String:
  match a:
    case Prop{n, v}:
      n
    case Once{n, v}:
      n
    case On{n, v}:
      n
    case OnStop{n, v}:
      n
    case OnKey{n, v}:
      n
    case Graft{n, v}:
      n
    case Mark{n, v}:
      n

def attr.snd(a: Attr) -> String:
  match a:
    case Prop{n, v}:
      v
    case Once{n, v}:
      v
    case On{n, v}:
      v
    case OnStop{n, v}:
      v
    case OnKey{n, v}:
      v
    case Graft{n, v}:
      v
    case Mark{n, v}:
      v

def attr.make.go(k0: Bool, k1: Bool, k2: Bool, k3: Bool, k4: Bool, k5: Bool, n: String, v: String) -> Attr:
  match k0 k1 k2 k3 k4 k5:
    case True{} _ _ _ _ _:
      Prop{n, v}
    case False{} True{} _ _ _ _:
      Once{n, v}
    case False{} False{} True{} _ _ _:
      On{n, v}
    case False{} False{} False{} True{} _ _:
      OnStop{n, v}
    case False{} False{} False{} False{} True{} _:
      OnKey{n, v}
    case False{} False{} False{} False{} False{} True{}:
      Graft{n, v}
    case False{} False{} False{} False{} False{} False{}:
      Mark{n, v}

def attr.make(+k: U32, n: String, v: String) -> Attr:
  attr.make.go(U32.is_eq(k, 0), U32.is_eq(k, 1), U32.is_eq(k, 2), U32.is_eq(k, 3), U32.is_eq(k, 4), U32.is_eq(k, 5), n, v)

def attr.eq(+a: Attr, +b: Attr) -> Bool:
  U32.is_eq(attr.kind(a), attr.kind(b)) && (str.eq(attr.fst(a), attr.fst(b)) && str.eq(attr.snd(a), attr.snd(b)))

def attrs.eq(a: List<&2, Attr>, b: List<&2, Attr>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, xs} Con{y, ys}:
      attr.eq(x, y) && attrs.eq(xs, ys)
    case x y:
      False{}

def edit.text(same: Bool, s: String) -> Edit:
  match same:
    case True{}:
      EKeep{}
    case False{}:
      EText{s}

def edit.attrs(same: Bool, a: List<&2, Attr>) -> Maybe<&2, List<&2, Attr>>:
  match same:
    case True{}:
      None{}
    case False{}:
      Some{a}

def edit.html(same: Bool, h: String) -> Maybe<&2, String>:
  match same:
    case True{}:
      None{}
    case False{}:
      Some{h}

# Whether every child is kept as it is.
def kids.kept(ks: List<&2, Kid>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{KSame{EKeep{}}, rest}:
      kids.kept(rest)
    case Con{k, rest}:
      False{}

def edit.node.if(kept: Bool, ae: Maybe<&2, List<&2, Attr>>, ks: List<&2, Kid>) -> Edit:
  match kept:
    case True{}:
      EKeep{}
    case False{}:
      ENode{ae, ks}

def edit.node.mk(ae: Maybe<&2, List<&2, Attr>>, +ks: List<&2, Kid>) -> Edit:
  match ae:
    case None{}:
      edit.node.if(kids.kept(ks), None{}, ks)
    case Some{a}:
      ENode{Some{a}, ks}

def edit.node(same: Bool, ae: Maybe<&2, List<&2, Attr>>, ks: Unit -> List<&2, Kid>, n: Html) -> Edit:
  match same:
    case True{}:
      edit.node.mk(ae, ks(Unit{}))
    case False{}:
      ESwap{n}

def edit.raw.mk(ae: Maybe<&2, List<&2, Attr>>, he: Maybe<&2, String>) -> Edit:
  match ae he:
    case None{} None{}:
      EKeep{}
    case x y:
      ERaw{x, y}

def edit.raw(same: Bool, ae: Maybe<&2, List<&2, Attr>>, he: Maybe<&2, String>, n: Html) -> Edit:
  match same:
    case True{}:
      edit.raw.mk(ae, he)
    case False{}:
      ESwap{n}

# The edits that make the children olds into news.
def diff.kids(olds: List<&2, Html>, news: List<&2, Html>) -> List<&2, Kid>:
  match olds news:
    case Nil{} Nil{}:
      Nil{}
    case Con{o, os} Nil{}:
      KDrop{} <> diff.kids(os, Nil{})
    case Nil{} Con{n, ns}:
      KAdd{n} <> diff.kids(Nil{}, ns)
    case Con{HText{s1}, os} Con{HText{+s2}, ns}:
      KSame{edit.text(str.eq(s1, s2), s2)} <> diff.kids(os, ns)
    case Con{HNode{t1, k1, a1, c1}, os} Con{HNode{+t2, +k2, +a2, +c2}, ns}:
      KSame{edit.node(str.eq(t1, t2) && str.eq(k1, k2), edit.attrs(attrs.eq(a1, a2), a2), w => diff.kids(c1, c2),
        HNode{t2, k2, a2, c2})} <> diff.kids(os, ns)
    case Con{HRaw{t1, k1, a1, h1}, os} Con{HRaw{+t2, +k2, +a2, +h2}, ns}:
      KSame{edit.raw(str.eq(t1, t2) && str.eq(k1, k2), edit.attrs(attrs.eq(a1, a2), a2), edit.html(str.eq(h1, h2), h2),
        HRaw{t2, k2, a2, h2})} <> diff.kids(os, ns)
    case Con{o, os} Con{n, ns}:
      KSame{ESwap{n}} <> diff.kids(os, ns)

# diff.kids as a loop: the edits so far kept reversed in acc, so that a long
# row of children (a chat's items, a run's calls) costs no stack: JavaScript
# has no loop for a call that is not last (`k <> diff.kids(os, ns)` takes a
# frame per child), and an iPhone's stack holds far fewer frames than a
# desktop's. The same edits as diff.kids (proof/Web.bend: loop_eq).
def diff.kids.loop(olds: List<&2, Html>, news: List<&2, Html>, acc: List<&2, Kid>) -> List<&2, Kid>:
  match olds news:
    case Nil{} Nil{}:
      List.reverse(&2, Kid, acc)
    case Con{o, os} Nil{}:
      diff.kids.loop(os, Nil{}, KDrop{} <> acc)
    case Nil{} Con{n, ns}:
      diff.kids.loop(Nil{}, ns, KAdd{n} <> acc)
    case Con{HText{s1}, os} Con{HText{+s2}, ns}:
      diff.kids.loop(os, ns, KSame{edit.text(str.eq(s1, s2), s2)} <> acc)
    case Con{HNode{t1, k1, a1, c1}, os} Con{HNode{+t2, +k2, +a2, +c2}, ns}:
      diff.kids.loop(os, ns, KSame{edit.node(str.eq(t1, t2) && str.eq(k1, k2), edit.attrs(attrs.eq(a1, a2), a2), w => diff.kids.loop(c1, c2, Nil{}),
        HNode{t2, k2, a2, c2})} <> acc)
    case Con{HRaw{t1, k1, a1, h1}, os} Con{HRaw{+t2, +k2, +a2, +h2}, ns}:
      diff.kids.loop(os, ns, KSame{edit.raw(str.eq(t1, t2) && str.eq(k1, k2), edit.attrs(attrs.eq(a1, a2), a2), edit.html(str.eq(h1, h2), h2),
        HRaw{t2, k2, a2, h2})} <> acc)
    case Con{o, os} Con{n, ns}:
      diff.kids.loop(os, ns, KSame{ESwap{n}} <> acc)

def kid.edit(ks: List<&2, Kid>, b: Html) -> Edit:
  match ks:
    case Con{KSame{e}, rest}:
      e
    case x:
      ESwap{b}

# The edit that makes the view a into b: diff.kids's, by the loop.
def diff(a: Html, +b: Html) -> Edit:
  kid.edit(diff.kids.loop([a], [b], Nil{}), b)

# What an edit means: what it makes of the old node (and the children's
# edits, of the old children). LAWS.bend: applying diff(a, b) to a gives b,
# and diff(a, a) is EKeep.
def apply.attrs(ae: Maybe<&2, List<&2, Attr>>, a: List<&2, Attr>) -> List<&2, Attr>:
  match ae:
    case None{}:
      a
    case Some{n}:
      n

def apply.html(he: Maybe<&2, String>, h: String) -> String:
  match he:
    case None{}:
      h
    case Some{n}:
      n

def apply.kids(ks: List<&2, Kid>, olds: List<&2, Html>) -> List<&2, Html>:
  match ks olds:
    case Nil{} os:
      Nil{}
    case Con{KDrop{}, ks2} Con{o, os}:
      apply.kids(ks2, os)
    case Con{KAdd{n}, ks2} os:
      n <> apply.kids(ks2, os)
    case Con{KSame{EKeep{}}, ks2} Con{o, os}:
      o <> apply.kids(ks2, os)
    case Con{KSame{ESwap{n}}, ks2} Con{o, os}:
      n <> apply.kids(ks2, os)
    case Con{KSame{EText{s}}, ks2} Con{o, os}:
      HText{s} <> apply.kids(ks2, os)
    case Con{KSame{ENode{ae, kks}}, ks2} Con{HNode{t, k, a, c}, os}:
      HNode{t, k, apply.attrs(ae, a), apply.kids(kks, c)} <> apply.kids(ks2, os)
    case Con{KSame{ERaw{ae, he}}, ks2} Con{HRaw{t, k, a, h}, os}:
      HRaw{t, k, apply.attrs(ae, a), apply.html(he, h)} <> apply.kids(ks2, os)
    case Con{x, ks2} os:
      apply.kids(ks2, os)

def html.first(hs: List<&2, Html>, a: Html) -> Html:
  match hs:
    case Con{h, rest}:
      h
    case Nil{}:
      a

def apply(e: Edit, +a: Html) -> Html:
  html.first(apply.kids([KSame{e}], [a]), a)

# Rendering to HTML
# -----------------

# A page's HTML, for a server to send before the script runs (server-side
# rendering): text escaped, attributes and properties as attributes, handlers
# left to runtime.js.

# s with & < > " written as entities: so text and attribute values cannot open
# a tag or close an attribute (LAWS.bend, page_escape_safe).
def esc.pick(amp: Bool, lt: Bool, gt: Bool, quot: Bool, x: U32, r: String) -> String:
  match amp lt gt quot:
    case True{} _ _ _:
      "&amp;" ++ r
    case False{} True{} _ _:
      "&lt;" ++ r
    case False{} False{} True{} _:
      "&gt;" ++ r
    case False{} False{} False{} True{}:
      "&quot;" ++ r
    case False{} False{} False{} False{}:
      SCon{Chr{x}, r}

def escape(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{Chr{+x}, rest}:
      esc.pick(U32.is_eq(x, 38), U32.is_eq(x, 60), U32.is_eq(x, 62), U32.is_eq(x, 34), x, escape(rest))

# Whether s has no < > or ".
def safe(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+x}, rest}:
      Bool.not(U32.is_eq(x, 60)) && (Bool.not(U32.is_eq(x, 62)) && (Bool.not(U32.is_eq(x, 34)) && safe(rest)))

# Elements with no closing tag.
def void(+t: String) -> Bool:
  String.eq(t, "input") || (String.eq(t, "br") || (String.eq(t, "img") || (String.eq(t, "hr") || (String.eq(t, "meta") ||
    (String.eq(t, "link") || (String.eq(t, "area") || (String.eq(t, "base") || (String.eq(t, "col") || (String.eq(t, "embed") ||
    (String.eq(t, "source") || (String.eq(t, "track") || String.eq(t, "wbr"))))))))))))

def render.flag.on(+n: String, on: Bool) -> String:
  match on:
    case True{}:
      " " ++ n
    case False{}:
      ""

# A property that is a flag (checked, disabled, selected) is there unless it
# is "" or "false", as runtime.js sets it.
def render.flag(+n: String, +v: String, flag: Bool) -> String:
  match flag:
    case True{}:
      render.flag.on(n, Bool.not(String.eq(v, "") || String.eq(v, "false")))
    case False{}:
      " " ++ n ++ "=\"" ++ escape(v) ++ "\""

def render.attr(a: Attr) -> String:
  match a:
    case Prop{+n, +v}:
      render.flag(n, v, String.eq(n, "checked") || (String.eq(n, "disabled") || String.eq(n, "selected")))
    case Once{+n, +v}:
      render.flag(n, v, String.eq(n, "checked") || (String.eq(n, "disabled") || String.eq(n, "selected")))
    case On{e, t}:
      ""
    case OnStop{e, t}:
      ""
    case OnKey{k, t}:
      ""
    case Graft{k, t}:
      ""
    case Mark{k, t}:
      ""

def render.attrs(as: List<&2, Attr>) -> String:
  match as:
    case Nil{}:
      ""
    case Con{a, rest}:
      render.attr(a) ++ render.attrs(rest)

def render.close(+t: String, inner: String, v: Bool) -> String:
  match v:
    case True{}:
      ""
    case False{}:
      inner ++ "</" ++ t ++ ">"

def render.list(hs: List<&2, Html>) -> String:
  match hs:
    case Nil{}:
      ""
    case Con{HText{s}, rest}:
      escape(s) ++ render.list(rest)
    case Con{HNode{+t, k, a, c}, rest}:
      "<" ++ t ++ render.attrs(a) ++ ">" ++ render.close(t, render.list(c), void(t)) ++ render.list(rest)
    case Con{HRaw{+t, k, a, h}, rest}:
      "<" ++ t ++ render.attrs(a) ++ ">" ++ h ++ "</" ++ t ++ ">" ++ render.list(rest)

def render(h: Html) -> String:
  render.list([h])

# The browser
# -----------

# Listens, as the browser's own words go: an event at a place, its default
# left to it (passive) or not, before the target's handlers (capture), at
# most one a display frame (frame).
def listen(tag: String, src: Src, event: String, qs: List<&2, Query>) -> Effect:
  Listen{tag, src, event, False{}, False{}, False{}, qs}

def listen.passive(tag: String, src: Src, event: String, qs: List<&2, Query>) -> Effect:
  Listen{tag, src, event, True{}, False{}, False{}, qs}

def listen.capture(tag: String, src: Src, event: String, qs: List<&2, Query>) -> Effect:
  Listen{tag, src, event, False{}, True{}, False{}, qs}

def listen.frame(tag: String, src: Src, event: String, qs: List<&2, Query>) -> Effect:
  Listen{tag, src, event, True{}, False{}, True{}, qs}

# Reading answers
# ---------------

# s reversed onto acc (a loop).
def rev(s: String, acc: String) -> String:
  match s:
    case SNil{}:
      acc
    case SCon{h, t}:
      rev(t, SCon{h, acc})

# How far fields has read: a length (len, n its digits so far), or a field
# (n of its characters left, the field so far reversed in cur); the fields
# read, the last first.
type Fields is Data:
  Fields{+len: Bool, +n: Nat, +cur: String, +acc: List<&2, String>}

# After character c: a colon ends a length (a field of 0 characters ends
# there too), a digit adds to it; in a field, its last character ends it.
def fields.next(len: Bool, colon: Bool, one: Bool, zero: Bool, +n: Nat, +c: U32, cur: String, acc: List<&2, String>) -> Fields:
  match len colon one zero:
    case True{} True{} _ True{}:
      Fields{True{}, 0n, "", "" <> acc}
    case True{} True{} _ False{}:
      Fields{False{}, n, "", acc}
    case True{} False{} _ _:
      Fields{True{}, Nat.add(Nat.mul(n, 10n), U32.to_nat(U32.sub(c, 48))), cur, acc}
    case False{} _ True{} _:
      Fields{True{}, 0n, "", rev(SCon{Chr{c}, cur}, "") <> acc}
    case False{} _ False{} _:
      Fields{False{}, Nat.sub(n, 1n), SCon{Chr{c}, cur}, acc}

# A loop: an answer is as long as the page asks (every item's place).
def fields.go(s: String, st: Fields) -> List<&2, String>:
  match s st:
    case SNil{} Fields{l, n, cur, acc}:
      List.reverse(&2, String, acc)
    case SCon{Chr{+c}, t} Fields{+l, +n, cur, acc}:
      fields.go(t, fields.next(l, U32.is_eq(c, 58), Nat.is_eq(n, 1n), Nat.is_eq(n, 0n), n, c, cur, acc))

# The fields of an answer: each is its length in characters, ":", then that
# many characters (runtime.js's `field`), so any text crosses as it is.
def fields(s: String) -> List<&2, String>:
  fields.go(s, Fields{True{}, 0n, "", []})

# An answer written as runtime.js writes one (for tests and servers).
def field(+s: String) -> String:
  Nat.show(String.length(s)) ++ ":" ++ s

def fields.write(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{+x, t}:
      field(x) ++ fields.write(t)

def num(+s: String) -> F32:
  Maybe.default(&2, F32, F32.read(s), 0.0)

def flag(+s: String) -> Bool:
  String.eq(s, "1")

def u32.of(+s: String) -> U32:
  Maybe.default(&2, U32, U32.read(s), 0)

# A Fetch's answer: its status (0: none came) and its body.
type Reply is Data:
  Reply{+status: U32, +body: String}

def reply.of(fs: List<&2, String>) -> Reply:
  match fs:
    case Con{+s, Con{b, Nil{}}}:
      Reply{u32.of(s), b}
    case x:
      Reply{0, ""}

# a Fetch's answer read back (runtime.js writes its status and body as
# fields)
def reply(+v: String) -> Reply:
  reply.of(fields(v))

# whether a status says the request went well (2xx)
def reply.ok(+r: Reply) -> Bool:
  match r:
    case Reply{+st, b}:
      U32.is_ge(st, 200) && U32.is_lt(st, 300)

# A Fetched's answer: its status, its body, and the values of the headers
# it asked for, in its order.
type Replied is Data:
  Replied{+status: U32, +body: String, +heads: List<&2, String>}

def replied.of(fs: List<&2, String>) -> Replied:
  match fs:
    case Con{+s, Con{+b, +hs}}:
      Replied{u32.of(s), b, hs}
    case x:
      Replied{0, "", []}

def replied(+v: String) -> Replied:
  replied.of(fields(v))

# its status and body, as a Fetch's
def replied.reply(r: Replied) -> Reply:
  match r:
    case Replied{+st, +b, hs}:
      Reply{st, b}

# the value of the n-th header it asked for ("" past the last)
def replied.head(r: Replied, n: Nat) -> String:
  match r:
    case Replied{st, b, +hs}:
      Maybe.default(&2, String, List.get(&2, String, hs, n), "")

# Readers: each takes its query's fields off the front of the rest (what
# is missing reads as nothing: 0, "", not found).
def rd.str(fs: List<&2, String>) -> String & List<&2, String>:
  match fs:
    case Nil{}:
      ("", [])
    case Con{h, t}:
      (h, t)

def rd.num(fs: List<&2, String>) -> F32 & List<&2, String>:
  match fs:
    case Nil{}:
      (0.0, [])
    case Con{+h, t}:
      (num(h), t)

def rd.flag(fs: List<&2, String>) -> Bool & List<&2, String>:
  match fs:
    case Nil{}:
      (False{}, [])
    case Con{+h, t}:
      (flag(h), t)

def rd.u32(fs: List<&2, String>) -> U32 & List<&2, String>:
  match fs:
    case Nil{}:
      (0, [])
    case Con{+h, t}:
      (u32.of(h), t)

type Win is Data:
  Win{+y: F32, +h: F32, +w: F32, +page: F32, +vtop: F32, +vh: F32, +fixed: F32}

def rd.win(fs: List<&2, String>) -> Win & List<&2, String>:
  match fs:
    case Con{+y, Con{+h, Con{+w, Con{+p, Con{+vt, Con{+vh, Con{+fx, r}}}}}}}:
      (Win{num(y), num(h), num(w), num(p), num(vt), num(vh), num(fx)}, r)
    case r:
      (Win{0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0}, [])

type Box is Data:
  Box{+found: Bool, +top: F32, +bottom: F32, +height: F32, +width: F32, +hidden: Bool}

def rd.box(fs: List<&2, String>) -> Box & List<&2, String>:
  match fs:
    case Con{+f, Con{+t, Con{+b, Con{+h, Con{+w, Con{+hd, r}}}}}}:
      (Box{flag(f), num(t), num(b), num(h), num(w), flag(hd)}, r)
    case r:
      (Box{False{}, 0.0, 0.0, 0.0, 0.0, False{}}, [])

# An element QBoxes found: its id, top and bottom.
type At is Data:
  At{+id: String, +top: F32, +bottom: F32}

def rd.ats(n: Nat, fs: List<&2, String>, acc: List<&2, At>) -> List<&2, At> & List<&2, String>:
  match n fs:
    case 0n r:
      (List.reverse(&2, At, acc), r)
    case 1n+p Con{i, Con{+t, Con{+b, r}}}:
      rd.ats(p, r, At{i, num(t), num(b)} <> acc)
    case 1n+p r:
      (List.reverse(&2, At, acc), [])

def rd.boxes(fs: List<&2, String>) -> List<&2, At> & List<&2, String>:
  match fs:
    case Nil{}:
      ([], [])
    case Con{+n, r}:
      rd.ats(U32.to_nat(u32.of(n)), r, [])

def rd.prop.of(found: Bool, v: String) -> Maybe<&2, String>:
  match found:
    case True{}:
      Some{v}
    case False{}:
      None{}

def rd.prop(fs: List<&2, String>) -> Maybe<&2, String> & List<&2, String>:
  match fs:
    case Con{+f, Con{v, r}}:
      (rd.prop.of(flag(f), v), r)
    case r:
      (None{}, [])

type Focused is Data:
  Focused{+tag: String, +kind: String, +id: String, +editable: Bool}

def rd.focus(fs: List<&2, String>) -> Focused & List<&2, String>:
  match fs:
    case Con{t, Con{k, Con{i, Con{+e, r}}}}:
      (Focused{t, k, i, flag(e)}, r)
    case r:
      (Focused{"", "", "", False{}}, [])

type Target is Data:
  Target{+found: Bool, +attr: String, +tag: String, +id: String}

def rd.target(fs: List<&2, String>) -> Target & List<&2, String>:
  match fs:
    case Con{+f, Con{a, Con{t, Con{i, r}}}}:
      (Target{flag(f), a, t, i}, r)
    case r:
      (Target{False{}, "", "", ""}, [])

# A file an event carried: runtime.js keeps it under its handle.
type Picked is Data:
  Picked{+handle: U32, +name: String, +kind: String, +size: U32}

def rd.pickeds(n: Nat, fs: List<&2, String>, acc: List<&2, Picked>) -> List<&2, Picked> & List<&2, String>:
  match n fs:
    case 0n r:
      (List.reverse(&2, Picked, acc), r)
    case 1n+p Con{+h, Con{nm, Con{k, Con{+s, r}}}}:
      rd.pickeds(p, r, Picked{u32.of(h), nm, k, u32.of(s)} <> acc)
    case 1n+p r:
      (List.reverse(&2, Picked, acc), [])

def rd.files(fs: List<&2, String>) -> List<&2, Picked> & List<&2, String>:
  match fs:
    case Nil{}:
      ([], [])
    case Con{+n, r}:
      rd.pickeds(U32.to_nat(u32.of(n)), r, [])

type Local is Data:
  Local{+found: Bool, +day: String, +time: String, +date: String, +full: String}

def rd.local(fs: List<&2, String>) -> Local & List<&2, String>:
  match fs:
    case Con{+f, Con{d, Con{t, Con{m, Con{a, r}}}}}:
      (Local{flag(f), d, t, m, a}, r)
    case r:
      (Local{False{}, "", "", "", ""}, [])

type Place is Data:
  Place{+origin: String, +path: String, +query: String, +hash: String}

def rd.place(fs: List<&2, String>) -> Place & List<&2, String>:
  match fs:
    case Con{o, Con{p, Con{q, Con{h, r}}}}:
      (Place{o, p, q, h}, r)
    case r:
      (Place{"", "", "", ""}, [])

# The wall clock: whole seconds since 1970-01-01 UTC (a U32 holds them
# until 2106) and the milliseconds past them.
type Clock is Data:
  Clock{+secs: U32, +ms: U32}

def rd.clock(fs: List<&2, String>) -> Clock & List<&2, String>:
  match fs:
    case Con{+s, Con{+m, r}}:
      (Clock{u32.of(s), u32.of(m)}, r)
    case r:
      (Clock{0, 0}, [])

type SvgPt is Data:
  SvgPt{+found: Bool, +x: F32, +y: F32}

type SvgAt is Data:
  SvgAt{+found: Bool, +x: String, +y: String}

def rd.svgat(fs: List<&2, String>) -> SvgAt & List<&2, String>:
  match fs:
    case Con{+f, Con{+x, Con{+y, r}}}:
      (SvgAt{flag(f), x, y}, r)
    case r:
      (SvgAt{False{}, "0", "0"}, [])

def rd.svgpt(fs: List<&2, String>) -> SvgPt & List<&2, String>:
  match fs:
    case Con{+f, Con{+x, Con{+y, r}}}:
      (SvgPt{flag(f), num(x), num(y)}, r)
    case r:
      (SvgPt{False{}, 0.0, 0.0}, [])

# An answer, read against the queries that asked it: each query's answer,
# in order, as data to match on.
type Got is Data:
  AWin{+win: Win}
  ABox{+box: Box}
  ABoxes{+ats: List<&2, At>}
  AProp{+v: Maybe<&2, String>}
  # QStyle's, QEvent's, QData's
  AStr{+s: String}
  AFocus{+focus: Focused}
  ATarget{+target: Target}
  AFiles{+files: List<&2, Picked>}
  ALocal{+local: Local}
  APlace{+place: Place}
  AClock{+clock: Clock}
  ASvgPt{+pt: SvgPt}
  ASvgAt{+at: SvgAt}

def got.win(p: Win & List<&2, String>) -> Got & List<&2, String>:
  (w, r) = p
  (AWin{w}, r)

def got.box(p: Box & List<&2, String>) -> Got & List<&2, String>:
  (b, r) = p
  (ABox{b}, r)

def got.boxes(p: List<&2, At> & List<&2, String>) -> Got & List<&2, String>:
  (b, r) = p
  (ABoxes{b}, r)

def got.prop(p: Maybe<&2, String> & List<&2, String>) -> Got & List<&2, String>:
  (v, r) = p
  (AProp{v}, r)

def got.str(p: String & List<&2, String>) -> Got & List<&2, String>:
  (v, r) = p
  (AStr{v}, r)

def got.focus(p: Focused & List<&2, String>) -> Got & List<&2, String>:
  (v, r) = p
  (AFocus{v}, r)

def got.target(p: Target & List<&2, String>) -> Got & List<&2, String>:
  (v, r) = p
  (ATarget{v}, r)

def got.files(p: List<&2, Picked> & List<&2, String>) -> Got & List<&2, String>:
  (v, r) = p
  (AFiles{v}, r)

def got.local(p: Local & List<&2, String>) -> Got & List<&2, String>:
  (v, r) = p
  (ALocal{v}, r)

def got.place(p: Place & List<&2, String>) -> Got & List<&2, String>:
  (v, r) = p
  (APlace{v}, r)

def got.clock(p: Clock & List<&2, String>) -> Got & List<&2, String>:
  (v, r) = p
  (AClock{v}, r)

def got.svgpt(p: SvgPt & List<&2, String>) -> Got & List<&2, String>:
  (v, r) = p
  (ASvgPt{v}, r)

def got.svgat(p: SvgAt & List<&2, String>) -> Got & List<&2, String>:
  (v, r) = p
  (ASvgAt{v}, r)

def got.one(q: Query, fs: List<&2, String>) -> Got & List<&2, String>:
  match q:
    case QWin{}:
      got.win(rd.win(fs))
    case QBox{s}:
      got.box(rd.box(fs))
    case QBoxes{s}:
      got.boxes(rd.boxes(fs))
    case QProp{s, n}:
      got.prop(rd.prop(fs))
    case QStyle{n}:
      got.str(rd.str(fs))
    case QFocus{}:
      got.focus(rd.focus(fs))
    case QEvent{p}:
      got.str(rd.str(fs))
    case QTarget{s, a}:
      got.target(rd.target(fs))
    case QFiles{}:
      got.files(rd.files(fs))
    case QData{k}:
      got.str(rd.str(fs))
    case QLocal{d}:
      got.local(rd.local(fs))
    case QPlace{}:
      got.place(rd.place(fs))
    case QClock{}:
      got.clock(rd.clock(fs))
    case QClip{}:
      got.str(rd.str(fs))
    case QSvgPt{s}:
      got.svgpt(rd.svgpt(fs))
    case QSvgAt{s}:
      got.svgat(rd.svgat(fs))

# What is left to read, and the answers read (the last first).
type Reading is Data:
  Reading{+fs: List<&2, String>, +acc: List<&2, Got>}

def got.push(p: Got & List<&2, String>, acc: List<&2, Got>) -> Reading:
  (g, r) = p
  Reading{r, g <> acc}

def got.step(q: Query, st: Reading) -> Reading:
  match st:
    case Reading{fs, acc}:
      got.push(got.one(q, fs), acc)

def answers.go(qs: List<&2, Query>, st: Reading) -> List<&2, Got>:
  match qs st:
    case Nil{} Reading{fs, acc}:
      List.reverse(&2, Got, acc)
    case Con{q, t} r:
      answers.go(t, got.step(q, r))

# The answers to qs that the fields of v give (v: what a Measure, a Listen
# or an Observe of qs sent back).
def answers(qs: List<&2, Query>, v: String) -> List<&2, Got>:
  answers.go(qs, Reading{fields(v), []})
