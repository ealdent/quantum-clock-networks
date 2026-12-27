import Formal.ClockPointerStats

/-!
Sharp leading cost of missing reports at one fixed bond. A fixed
fraction of blanks loses the large-size violation. If each lab misses
a fraction k/n the scaled excess tends to 1-4k.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

open Filter Topology

def ceiling (f : ℝ) (n : ℕ) := f * EdgeBell.optimum 1 n

theorem bound {n : ℕ} (p : 10 ≤ n) (v : EdgeBell.Directions) :
    EdgeBell.predicted n v 1 ≤ EdgeBell.optimum 1 n := by
  refine le_csSup ?_ ⟨v,rfl⟩
  refine ⟨2+EdgeBell.singletonRate n*(EdgeBell.K n*EdgeBell.leading 1+6),?_⟩
  rintro _ ⟨w,rfl⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (EdgeBell.uniform p zero_le_one le_rfl w)
    (EdgeBell.positive (by omega : 2 < n)).le)

theorem beats {n : ℕ} (f : ℝ) (a : 0 < f) :
    2 < ceiling f n → ∃ v, 2 < f * EdgeBell.predicted n v 1 := by
  intro k
  by_contra! h
  have t : EdgeBell.optimum 1 n ≤ 2/f := by
    apply csSup_le
    · exact ⟨_,EdgeBell.fourTilt,rfl⟩
    rintro _ ⟨v,rfl⟩
    rw [le_div_iff₀ a,mul_comm]
    exact h v
  exact k.not_ge (by rw [ceiling,mul_comm]; exact (le_div_iff₀ a).mp t)

theorem fixed_loss {f : ℝ} (h : f < 1) :
    ∀ᶠ n in atTop, ceiling f n < 2 := by
  have d := (EdgeBell.local_limit (b:=1) zero_le_one le_rfl).const_mul f
  exact d.eventually (gt_mem_nhds (by linarith : f*2 < 2))

def adjusted (k : ℝ) (n : ℕ) := (1-k/(n:ℝ))^2

theorem scaled_limit (k : ℝ) :
    Tendsto (fun n : ℕ => n*(ceiling (adjusted k n) n - 2)) atTop (𝓝 (1-4*k)) := by
  have t := (tendsto_one_div_atTop_nhds_zero_nat.const_mul (k^2)).sub
    (tendsto_const_nhds (x:=2*k))
  have m := EdgeBell.clear_limit.add (t.mul (EdgeBell.local_limit (b:=1) zero_le_one le_rfl))
  rw [show 1+(k^2*0-2*k)*2 = 1-4*k by ring] at m
  refine m.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n p
  have a : (n:ℝ) ≠ 0 := by exact_mod_cast p.ne'
  simp only [ceiling,adjusted]
  field_simp
  ring

theorem retain {k : ℝ} (h : k < 1/4) :
    ∀ᶠ n in atTop, ∃ v, 2 < adjusted k n * EdgeBell.predicted n v 1 := by
  filter_upwards [(scaled_limit k).eventually (lt_mem_nhds (by linarith : 0 < 1-4*k)),
    eventually_ge_atTop 1] with n a p
  have m : 1 ≤ (n:ℝ) := by exact_mod_cast p
  have d : 0 < adjusted k n :=
    sq_pos_of_pos (sub_pos.mpr ((div_lt_one (by linarith : 0 < (n:ℝ))).mpr (by linarith)))
  exact beats _ d (sub_pos.mp (pos_of_mul_pos_right a (by positivity)))

theorem lose {k : ℝ} (h : 1/4 < k) :
    ∀ᶠ n in atTop, ∀ v, adjusted k n * EdgeBell.predicted n v 1 < 2 := by
  filter_upwards [(scaled_limit k).eventually (gt_mem_nhds (by linarith : 1-4*k < 0)),
    eventually_ge_atTop 10] with n a p
  intro v
  have d : 0 ≤ adjusted k n := sq_nonneg _
  have m := mul_le_mul_of_nonneg_left (bound p v) d
  exact m.trans_lt (sub_neg.mp (neg_of_mul_neg_right a (Nat.cast_nonneg _)))

end ClockNetwork.Notebook
