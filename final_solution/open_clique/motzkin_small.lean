/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
-/

import Lean

-- Cross-multiplied exact values for the uniform points on K3 and K4.
theorem k3_uniform_objective : 3 * 3 = 1 * 9 := by omega

theorem k4_uniform_objective : 6 * 8 = 3 * 16 := by omega

theorem k3_value_is_below_k4_value : 1 * 8 < 3 * 3 := by omega
