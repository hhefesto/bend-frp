import Base

# Records with a getter and a setter per field, written out as Bend source,
# since Bend has no record update: a page's state is one record of many
# fields, and a step that changes one field would otherwise spell out all
# of them. An app lists its fields once (a name, a type, a first value) in
# a small program of its own, run as `bend StateGen.bend > State.bend`:
#
#   import ../../bend-frp/Record.bend as R
#
#   def main() -> IO(Unit):
#     IO.print(R.rec.source(["import Base", "import ./Api.bend as A"],
#       [R.rec.Record{"S", "", "init", [R.rec.Field{"tab", "U32", "0"},
#                                       R.rec.Field{"err", "String", "\"\""}]}]))
#
# writes the type `S{+tab: U32, +err: String}`, `init()` (each field its
# first value), and for each field `tab(s)` and `tab.to(s, v)`. A record's
# prefix ("b.") goes before each accessor's name, so two records can have
# fields of the same name. A field added to the list changes no other line
# of the app. (mugen-app's chat wrote its State.bend so, from a StateGen of
# its own; this is that writer, for any app.)
#
# Every def is prefixed `rec.` (a program's defs share one namespace).

type rec.Field is Data:
  rec.Field{+name: String, +ty: String, +init: String}

# a record: its type's name, the prefix of its accessors, the name of the
# def that makes its first value, its fields
type rec.Record is Data:
  rec.Record{+name: String, +prefix: String, +init: String, +fields: List<&2, rec.Field>}

# The names a pattern on a record binds: f0, f1, ..., with `hole` for field i.
def rec.names.pick(here: Bool, +j: U32, hole: String) -> String:
  match here:
    case True{}:
      hole
    case False{}:
      "f" ++ U32.show(j)

def rec.names.go(fs: List<&2, rec.Field>, +j: U32, +i: U32, +hole: String) -> List<&2, String>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      rec.names.pick(U32.is_eq(j, i), j, hole) <> rec.names.go(rest, (j + 1 : U32), i, hole)

def rec.names(+all: List<&2, rec.Field>, +i: U32, +hole: String) -> String:
  String.join(rec.names.go(all, 0, i, hole), ", ")

def rec.decls(fs: List<&2, rec.Field>) -> List<&2, String>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      match f:
        case rec.Field{n, t, d}:
          ("+" ++ n ++ ": " ++ t) <> rec.decls(rest)

def rec.inits(fs: List<&2, rec.Field>) -> List<&2, String>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      match f:
        case rec.Field{n, t, d}:
          d <> rec.inits(rest)

# Field i's getter and setter, of record r (its fields all), named p ++ field.
def rec.accessors(+r: String, +p: String, +all: List<&2, rec.Field>, fs: List<&2, rec.Field>, +i: U32) -> List<&2, String>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      match f:
        case rec.Field{+n, +t, d}:
          List.append(&2, String,
            ["",
             "def " ++ p ++ n ++ "(+s: " ++ r ++ ") -> " ++ t ++ ":",
             "  match s:",
             "    case " ++ r ++ "{" ++ rec.names(all, i, "v") ++ "}:",
             "      v",
             "",
             "def " ++ p ++ n ++ ".to(+s: " ++ r ++ ", +v: " ++ t ++ ") -> " ++ r ++ ":",
             "  match s:",
             "    case " ++ r ++ "{" ++ rec.names(all, i, "old") ++ "}:",
             "      " ++ r ++ "{" ++ rec.names(all, i, "v") ++ "}"],
            rec.accessors(r, p, all, rest, (i + 1 : U32)))

# one record's source: its type, its first value, its accessors
def rec.record(r: rec.Record) -> List<&2, String>:
  match r:
    case rec.Record{+n, +p, +init, +fs}:
      List.append(&2, String,
        ["",
         "type " ++ n ++ " is Data:",
         "  " ++ n ++ "{" ++ String.join(rec.decls(fs), ", ") ++ "}",
         "",
         "def " ++ init ++ "() -> " ++ n ++ ":",
         "  " ++ n ++ "{" ++ String.join(rec.inits(fs), ", ") ++ "}"],
        rec.accessors(n, p, fs, fs, 0))

def rec.records(rs: List<&2, rec.Record>) -> List<&2, String>:
  match rs:
    case Nil{}:
      []
    case Con{r, t}:
      List.append(&2, String, rec.record(r), rec.records(t))

# a module: its imports (lines as they are), a line saying which program
# wrote it (writer), then each record (one that a later one's fields name
# comes first)
def rec.source.by(+writer: String, heads: List<&2, String>, rs: List<&2, rec.Record>) -> String:
  String.join(List.append(&2, String, heads,
    List.append(&2, String, ["", "# Written by " ++ writer ++ " (bend-frp's Record.bend): a getter and a setter for each field."], rec.records(rs))), "\n")

# the same, written by StateGen.bend (a page's state)
def rec.source(heads: List<&2, String>, rs: List<&2, rec.Record>) -> String:
  rec.source.by("StateGen.bend", heads, rs)
