import Frontiers.path_capacity.extensions.QubitEntropy
import Mathlib.Analysis.Convex.Jensen

/-! For a qubit, the entropy of the mean and the mean entropy can be
compared using the *same* function at two different arguments. -/
namespace PathQubit
open Set Real Finset
noncomputable section

variable {a b s : ℝ}

theorem portion (h : s ∈ Set.Icc (0:ℝ) 1) (e : 0 < a) (f : a < s) :
    a * ent s < s * ent a := by
  have g := e.trans f
  have u : a/s < 1 := (div_lt_one g).mpr f
  have k := ent_concave.2 h (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    g.ne' (div_pos e g) (sub_pos.mpr u) (by ring)
  simp only [smul_eq_mul,mul_zero,ent_zero,add_zero,div_mul_cancel₀ _ g.ne'] at k
  rwa [div_mul_eq_mul_div,(div_lt_iff₀ g),mul_comm (ent a)] at k

theorem subadd_lt (h : s ∈ Set.Icc (0:ℝ) 1) (x : 0 < a) (y : 0 < b)
    (d : s = a + b) : ent s < ent a + ent b := by
  apply lt_of_mul_lt_mul_left _ h.1
  have u := portion h x (show a < s by linarith)
  have v := portion h y (show b < s by linarith)
  rw [show s * ent s = (a + b) * ent s by rw [d],add_mul,mul_add]
  exact add_lt_add u v

theorem subadd (h : s ∈ Set.Icc (0:ℝ) 1) (x : 0 ≤ a) (y : 0 ≤ b)
    (d : s = a + b) : ent s ≤ ent a + ent b := by
  rcases x.eq_or_lt with g|g
  · rw [d,← g,zero_add,ent_zero,zero_add]
  rcases y.eq_or_lt with k|k
  · rw [d,← k,add_zero,ent_zero,add_zero]
  exact (subadd_lt h g k d).le

variable {n : ℕ} {p w : Fin n → ℝ}

theorem cost_of_mixing (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) :
    ent ((∑ i, p i * w i)^2) ≤ ∑ i, p i * ent (w i^2) := by
  simpa only [smul_eq_mul,curve] using
    curve_convex.map_sum_le (fun i _ => (hp i).le) sp (fun i _ => hw i)

end
end PathQubit
