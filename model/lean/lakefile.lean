import Lake
open Lake DSL

require «risk-overlay» from git "https://github.com/Silhouette-Experimental/risk-kernel.git" @ "86c36ee39fa428a9c953f93ff6cfc0efa7b83480" / "model/lean"

package «risk-calendar»

@[default_target]
lean_lib «RiskCalendar»
