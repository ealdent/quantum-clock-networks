import Formal.ClockEventGroups

/-!
Test membership of the modular sum in any set of
floor(d/2) labels. At every fixed first or second
label exactly that fraction of the inputs is accepted.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {d : ℕ} [NeZero d]

def regular (f : Choice d → ℝ) (p : ℝ) :=
  (∀ y, ∑ i, f (i,y) = (d:ℝ)*p) ∧
  (∀ x, ∑ j, f (x,j) = (d:ℝ)*p)

def sumSet (S : Finset (ZMod d)) := univ.filter (fun q : Choice d => q.1+q.2 ∈ S)
theorem sum_regular (S : Finset (ZMod d)) :
    regular (flag (sumSet S)) (fraction d S.card) := by
  let g := fun i : ZMod d => if i ∈ S then (1:ℝ) else 0
  have a : ∑ i, g i = (d:ℝ)*fraction d S.card := by
    rw [fraction,mul_div_cancel₀ _ pos_d.ne']
    simp [g]
  have z (i j : ZMod d) : flag (sumSet S) (i,j) = g (i+j) := by simp [flag,sumSet,g]
  constructor
  · intro y
    simp_rw [z]
    exact (Equiv.sum_comp (Equiv.addRight y) g).trans a
  intro x
  simp_rw [z]
  exact (Equiv.sum_comp (Equiv.addLeft x) g).trans a

theorem half_set : ∃ S : Finset (Choice d), regular (flag S) (fraction d (d/2)) := by
  obtain ⟨S,_,e⟩ := exists_subset_card_eq (s:=(univ:Finset (ZMod d)))
    (n:=d/2) (by rw [card_univ,ZMod.card];exact Nat.div_le_self _ _)
  exact ⟨sumSet S,by rw [← e];exact sum_regular S⟩

variable (f : Choice d → ℝ) (p : ℝ) (h : regular f p)
def centered (q : Choice d) := f q - p
include h
theorem zero_sums : regular (centered f p) 0 := by
  constructor
  · intro y
    simp only [centered,sum_sub_distrib,h.1,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
      sub_self,mul_zero]
  intro x
  simp only [centered,sum_sub_distrib,h.2,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    sub_self,mul_zero]

theorem total_yes : ∑ q, f q = (d:ℝ)^2*p := by
  rw [Fintype.sum_prod_type]
  simp only [h.2,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

theorem centered_value (a : bit f) :
    ∑ q, centered f p q * f q = (d:ℝ)^2*spread p := by
  have z (q : Choice d) : centered f p q * f q = f q*(1-p) := by
    unfold centered
    rcases a q with v|v <;> rw [v] <;> ring
  simp only [z,← sum_mul,total_yes f p h,spread]
  ring

theorem centered_sq (a : bit f) :
    ∑ q, (centered f p q)^2 = (d:ℝ)^2*spread p := by
  have z (q : Choice d) : (centered f p q)^2 =
      centered f p q * f q - centered f p q * p := by unfold centered;ring
  simp only [z,sum_sub_distrib,centered_value f p h a,← sum_mul,
    total_yes _ _ (zero_sums f p h),mul_zero,zero_mul,sub_zero]

end ClockNetwork.Event
