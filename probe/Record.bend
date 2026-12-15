import Base
import ../Record.bend as R

# Record.bend's writer on a record of two fields, against the source
# worked out by hand: the type, its first value, a getter and a setter per
# field (the setter's pattern names the field it replaces `old`), the
# prefix before each accessor's name.

def main() -> String:
  R.rec.source(["import Base"],
    [R.rec.Record{"B", "b.", "b.init", [R.rec.Field{"on", "Bool", "False{}"}, R.rec.Field{"n", "U32", "7"}]}])
