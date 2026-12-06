module

import Tools.UnusedAudit

/-- `lake exe unused-audit`: the declarations of this package that no root reaches (`TOOLS.md` §7). -/
public def main (args : List String) : IO UInt32 := Tools.UnusedAudit.main args
