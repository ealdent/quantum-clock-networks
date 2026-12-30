import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}

/-- h is inverse mode frequency. The dimensionless scaled coordinates
are y = √z q and v = h y'. We propagate the terminal vector (0,1)
backward. The symplectic inverse has second column (-b,a). -/
def q (h z : ℝ) := 1+(h/z)^2/4

structure Ray (h s t a b : ℝ) where
  y : ℝ → ℝ
  v : ℝ → ℝ
  hp : 0 < h
  sp : 0 < s
  tp : 0 < t
  ya : y s = -b
  va : v s = a
  yt : y t = 0
  vt : v t = 1
  dy : ∀ z : ℝ, 0 < z → HasDerivAt y (v z/h) z
  dv : ∀ z : ℝ, 0 < z → HasDerivAt v (-q h z * y z/h) z

theorem ratio (h : ℝ) {z : ℝ} (p : 0 < z) :
    HasDerivAt (fun x : ℝ => h/x) (-h/z^2) z := by
  convert (hasDerivAt_const z h).div (hasDerivAt_id' z) p.ne' using 1
  simp

theorem q_deriv (h : ℝ) {z : ℝ} (p : 0 < z) :
    HasDerivAt (q h) (-h^2/(2*z^3)) z := by
  convert ((((ratio h p).fun_pow 2).div_const 4).const_add 1) using 1
  norm_num
  field_simp
  ring

theorem q_pos (h z : ℝ) : 0 < q h z := by unfold q; positivity

namespace Ray
variable (r : Ray h s t a b)

def energy (z : ℝ) := q h z * (r.y z)^2+(r.v z)^2

theorem energy_deriv {z : ℝ} (p : 0 < z) :
    HasDerivAt r.energy (-h^2/(2*z^3)*(r.y z)^2) z := by
  convert ((q_deriv h p).mul ((r.dy z p).fun_pow 2)).add
    ((r.dv z p).fun_pow 2) using 1
  norm_num
  ring

theorem dual_deriv {z : ℝ} (p : 0 < z) :
    HasDerivAt (fun u => r.energy u/q h u)
      (h^2/(2*z^3)*(r.v z)^2/(q h z)^2) z := by
  convert (r.energy_deriv p).div (q_deriv h p) (q_pos h z).ne' using 1
  unfold energy
  ring

end Ray
end ModularTime.Gowdy

