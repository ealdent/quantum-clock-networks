import ModularTime.GowPropagation
import Mathlib.Analysis.PSeries
import ModularTime.GowCarrier

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
/-- The cubic weight is critical in one spatial dimension. -/
def finiteCost (f : ℕ → ℝ) := Summable (fun n => f n/(tick n)^3)
def close (a b : ℕ → ℝ) := finiteCost (fun n => (a n-b n)^2)
def base (t : ℝ) (n : ℕ) := reference (tick n) t
abbrev Waves := ∀ n, Moments (tick n)

namespace Waves

def regular (w : Waves) (z : ℝ) := finiteCost (fun n => (w n).excess z)
def powers (w : Waves) (z : ℝ) (n : ℕ) := (w n).P z

end Waves

theorem no_tick : ¬Summable tick := by
  intro v
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff 1).mp
  simpa [tick] using v

theorem tick_sum {j : ℕ} (u : 1 < j) : Summable (fun n => tick n^j) := by
  simpa [tick] using (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr u)

theorem tick_unit (n : ℕ) : tick n ≤ 1 := by
  unfold tick
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem finiteCost.small {f : ℕ → ℝ} (v : finiteCost f) :
    Tendsto f atTop (𝓝 0) := by
  have r := (show Summable (fun n => f n/(tick n)^3) from v).tendsto_atTop_zero
  have a := r.mul (small_tick.pow 3)
  rw [zero_mul] at a
  exact a.congr (fun n => div_mul_cancel₀ (f n) (pow_ne_zero _ (tick_pos n).ne'))

theorem finiteCost.dominate {f g : ℕ → ℝ} (v : finiteCost f) (C : ℝ)
    (d : ∀ᶠ n in atTop, |g n| ≤ C*f n) : finiteCost g := by
  unfold finiteCost at v ⊢
  apply Summable.of_norm_bounded_eventually_nat (v.mul_left C)
  filter_upwards [d] with n m
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos (tick_pos n) _),← mul_div_assoc]
  exact div_le_div_of_nonneg_right m (pow_pos (tick_pos n) _).le

theorem finiteCost.sum {f g : ℕ → ℝ} (a : finiteCost f) (b : finiteCost g) :
    finiteCost (fun n => f n+g n) := by
  unfold finiteCost at *
  simpa only [add_div] using a.add b

theorem finiteCost.six : finiteCost (fun n => tick n^6) := by
  unfold finiteCost
  refine (tick_sum (show 1 < 3 by decide)).congr (fun n => ?_)
  have p := tick_pos n
  field_simp

theorem close.flip {a b : ℕ → ℝ} (ab : close a b) : close b a := by
  unfold close at *
  have h : (fun n => (b n-a n)^2)=(fun n => (a n-b n)^2) := by funext n; ring
  rwa [h]

theorem close.trans {a b c : ℕ → ℝ} (ab : close a b) (bc : close b c) : close a c := by
  unfold close at *
  apply (ab.sum bc).dominate 2
  refine Eventually.of_forall (fun n => ?_)
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith only [sq_nonneg (a n-2*b n+c n)]

namespace Waves
variable {w : Waves}

theorem move (p : 0 < s) (r : 0 < t) (b : w.regular s) : w.regular t := by
  unfold regular finiteCost at *
  have a := (small_tick.pow 3).const_mul (cost s t)
  norm_num at a
  apply Summable.of_norm_bounded_eventually_nat
    ((b.mul_left 2).add ((tick_sum (show 1 < 3 by decide)).mul_left (2*(cost s t)^2)))
  filter_upwards [a.eventually (gt_mem_nhds zero_lt_one)] with n g
  have v := (w n).transport p r (le_of_lt g)
  have h := tick_pos n
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg ((w n).nonnegative r) (by positivity))]
  simpa only [add_div, mul_div_assoc] using
    (div_le_div_of_nonneg_right v (pow_pos h 3).le).trans_eq
    (show (2*(w n).excess s+2*(cost s t)^2*tick n^6)/tick n^3 =
      2*((w n).excess s/tick n^3)+2*(cost s t)^2*tick n^3 by field_simp)

theorem conserved (w : Waves) (p : 0 < s) (r : 0 < t) :
    w.regular s ↔ w.regular t := ⟨move p r,move r p⟩

end Waves
end ModularTime.Gowdy

