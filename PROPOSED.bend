# Laws proposed since LAWS.bend (for the human to move into LAWS.bend,
# reword or drop): PROOF.bend proves them, as it proves LAWS.bend's.

import Base
import ./Web.bend as W

# A Fetch's answer (Web.bend's reply) reads back as runtime.js writes it:
# its status and its body, whatever the body holds (colons and digits, a
# newline, nothing); no answer is status 0.
law page_reply_read:
  {W.reply(W.fields.write(["404", "4:x:\n12"])) == W.Reply{404, "4:x:\n12"} : W.Reply}

law page_reply_empty:
  {W.reply(W.fields.write(["204", ""])) == W.Reply{204, ""} : W.Reply}

law page_reply_none:
  {W.reply("") == W.Reply{0, ""} : W.Reply}

# A status went well when it is a 2xx: 200 and 299 did; 199, 300, 404 and
# 0 did not.
law page_reply_ok:
  {(W.reply.ok(W.Reply{200, ""}) && W.reply.ok(W.Reply{299, ""})) == True{} : Bool}

law page_reply_not_ok:
  {(W.reply.ok(W.Reply{199, ""}) || (W.reply.ok(W.Reply{300, ""}) || (W.reply.ok(W.Reply{404, ""}) || W.reply.ok(W.Reply{0, ""})))) == False{} : Bool}
