import Formal.ClockLampFrameMoments

/-!
Factor a rank-two correlation matrix by fixing one coordinate
at one. A vanishing minor needs no division.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

theorem deviation {x y a : ℂ} (u : Complex.normSq x ≤ 1) (v : Complex.normSq y ≤ 1)
    (g : Complex.normSq (a - x*conj y) = (1-Complex.normSq x)*(1-Complex.normSq y)) :
    ∃ l k : ℂ, Complex.normSq x + Complex.normSq l = 1 ∧
      Complex.normSq y + Complex.normSq k = 1 ∧ x*conj y + l*conj k = a := by
  let r := Real.sqrt (1-Complex.normSq x)
  have e : Complex.normSq (r:ℂ) = 1-Complex.normSq x := by
    rw [Complex.normSq_ofReal,← pow_two]
    exact Real.sq_sqrt (sub_nonneg.mpr u)
  by_cases t : Complex.normSq x = 1
  · have d : a - x*conj y = 0 := Complex.normSq_eq_zero.mp (by rw [g,t,sub_self,zero_mul])
    refine ⟨0,Real.sqrt (1-Complex.normSq y),by simp [t],?_,by simpa using (sub_eq_zero.mp d).symm⟩
    rw [Complex.normSq_ofReal,← pow_two,Real.sq_sqrt (sub_nonneg.mpr v),add_sub_cancel]
  have n := sub_ne_zero.mpr (Ne.symm t)
  have h : (r:ℂ) ≠ 0 := by
    intro j
    exact n (by rw [← e,j,map_zero])
  refine ⟨r,conj ((a-x*conj y)/r),by rw [e,add_sub_cancel],?_,?_⟩
  · rw [Complex.normSq_conj,map_div₀,g,e,mul_div_cancel_left₀ _ n,add_sub_cancel]
  rw [starRingEnd_self_apply,mul_div_cancel₀ _ h,add_sub_cancel]

theorem factor {a b c : ℂ} (h : Complex.normSq a + Complex.normSq b + Complex.normSq c = 1)
    (g : (a*b*c).re = 0) :
    ∃ (q : Draw Bool) (z w : Bool → ℂ),
      (∀ i, Complex.normSq (z i) = 1) ∧ (∀ i, Complex.normSq (w i) = 1) ∧
      q.avg z = conj c ∧ q.avg w = b ∧ q.avg (fun i => z i * conj (w i)) = a := by
  have d (x : ℂ) := Complex.normSq_nonneg x
  have j : (a * conj (conj c*conj b)).re = 0 := by
    rw [map_mul,starRingEnd_self_apply,starRingEnd_self_apply,mul_comm c b,← mul_assoc,g]
  have e : Complex.normSq (a - conj c*conj b) =
      (1-Complex.normSq (conj c))*(1-Complex.normSq b) := by
    rw [Complex.normSq_sub,j,Complex.normSq_mul,Complex.normSq_conj,Complex.normSq_conj]
    linarith
  obtain ⟨l,k,p,r,i⟩ := deviation (by rw [Complex.normSq_conj]; linarith [d a,d b])
    (by linarith [d a,d c]) e
  obtain ⟨q,z,w,l',k',x,y,t⟩ := realize _ _ _ _ p r
  exact ⟨q,z,w,l',k',x,y,t.trans i⟩

end ClockNetwork.LampFrame
