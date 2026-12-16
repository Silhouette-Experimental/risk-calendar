import Lake
open Lake DSL

require risk from git "https://github.com/Silhouette-Experimental/risk-kernel.git" @ "andreas/verified-book" / "model/lean"

package «risk-calendar»

@[default_target]
lean_lib «RiskCalendar»
