import Lake
open Lake DSL

require «risk-overlay» from git "https://github.com/Silhouette-Experimental/risk-kernel.git" @ "d4a7f97b3a758f8fa4e83b8a004c40f9db6d0141" / "model/lean"

package «risk-calendar»

@[default_target]
lean_lib «RiskCalendar»
