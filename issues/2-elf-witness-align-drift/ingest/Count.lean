import NativeRustcX64.Code.Xmss.XmssVerify
import NativeRustcX64.Code.Xmss.WotsLeaf

def isInstr : Directive → Bool | .instr _ => true | _ => false
def kind : Directive → String
  | .instr (.regular _ _ (.nopalign ..)) => "nopalign" | .instr _ => "instr"
  | .label l => s!"label {l}" | _ => "data"

#eval (NativeRustcX64.Xmss.XmssVerify.code.length, (NativeRustcX64.Xmss.XmssVerify.code.filter isInstr).length)
#eval ((NativeRustcX64.Xmss.XmssVerify.code.drop 50).take 6).map kind
#eval (NativeRustcX64.Xmss.WotsLeaf.code.length, (NativeRustcX64.Xmss.WotsLeaf.code.filter isInstr).length)
#eval ((NativeRustcX64.Xmss.WotsLeaf.code.drop 445).take 6).map kind
