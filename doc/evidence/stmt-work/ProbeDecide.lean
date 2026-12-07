import KrakenRefinement.Statement.UserInit
open KrakenRefinement Out
set_option maxRecDepth 100000
example : userInitRegs.get? .app_view = some true := by decide +kernel
example : userInitRegs.get? .app_view = some true := by rfl
