import Formal.ClockWallProbe

/-!
Norm bounds for the single-site detector and its skew commutator.
These bounds hold before restriction to any legal or spectral sector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Readout
variable (u : Wave n q)

omit [NeZero q] in
theorem changes_flip (x y : Basis n q) : changes x y ↔ changes y x :=
  ⟨fun h => ⟨h.1.symm,fun d => h.2 d.symm⟩,fun h => ⟨h.1.symm,fun d => h.2 d.symm⟩⟩

omit [NeZero q] in
theorem change_size (x y : Basis n q) (h : changes x y) :
    ‖mark y - mark x‖ = 1 := by
  have d := h.2
  by_cases p : Wall.broken x.1 0 <;> by_cases k : Wall.broken y.1 0 <;>
    simp [mark,p,k] at d ⊢

def offered (u : Wave n q) (x y : Basis n q) :=
  if changes x y then Complex.normSq (u x) else 0

theorem payments :
    (∑ x, ∑ y, offered u x y) ≤ 2 * weight u := by
  rw [weight,mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp only [offered,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast few x) (Complex.normSq_nonneg _)

omit [NeZero q] in
theorem each_link (x y : Basis n q) :
    ‖if changes x y then conj (u x) * ((mark y - mark x) * u y) else 0‖ ≤
      (offered u x y + offered u y x)/2 := by
  unfold offered
  rw [changes_flip y x]
  by_cases p : changes x y
  · simp only [if_pos p,norm_mul,Complex.norm_conj,change_size x y p,one_mul,
      Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖u x‖-‖u y‖)]
  simp [p]

theorem exchange_bound : ‖exchange u u‖ ≤ 2 * weight u := by
  rw [local_exchange]
  refine (norm_sum_le ..).trans ((sum_le_sum fun x _ =>
    (norm_sum_le ..).trans (sum_le_sum fun y _ => each_link u x y)).trans ?_)
  simp only [← sum_div,sum_add_distrib]
  rw [sum_comm (f:=fun x y => offered u y x)]
  linarith [payments u]

theorem detectable :
    siteForm u u = ↑(∑ x : Basis n q, if Wall.broken x.1 0 then Complex.normSq (u x) else 0) := by
  rw [siteForm,dot,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases k : Wall.broken x.1 0
  · rw [filterSite,mark,if_pos k,one_mul,mul_comm,Complex.mul_conj,if_pos k]
  simp [filterSite,mark,k]

def centered (u v : Wave n q) := siteForm u v - dot u v / n

theorem centered_bound : ‖centered u u‖ ≤ weight u := by
  let s := ∑ x : Basis n q, if Wall.broken x.1 0 then Complex.normSq (u x) else 0
  have a : 0 ≤ s := sum_nonneg fun _ _ => by split; exact Complex.normSq_nonneg _; rfl
  have k : s ≤ weight u :=
    sum_le_sum fun _ _ => by split; exact le_rfl; exact Complex.normSq_nonneg _
  have j := weight_nn u
  have d : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  rw [centered,detectable,dot_self,← Complex.ofReal_natCast,← Complex.ofReal_div,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change |s - _| ≤ _
  rw [abs_le]
  constructor
  · linarith [div_le_self j d]
  linarith [div_nonneg j (Nat.cast_nonneg (α:=ℝ) n)]

end ClockNetwork.Resonance
