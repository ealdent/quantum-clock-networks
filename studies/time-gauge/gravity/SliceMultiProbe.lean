import SliceMulti
import SliceBinaryGenSymbol

/-! # Mixed geometric response on a finite patch of independent frames -/
noncomputable section
namespace ADM.Slice.Multi
open Pair Sample
open Sample.Binary (probe probe_bracket mixed_change skew cross response response_cross)
open scoped ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Finset X} {x : X} {A : Surface} {M : X → ℝ}
  (F : Bool → Frame) (i₀ : Bool) (h : ℝ)

private theorem two_branches (t s : Bool) (hg : Good (chart F i₀) S A) (hx : x ∈ S)
    (hm : Regular S ℝ M) (m : V →L[ℝ] ℝ) (ψ : E) :
    (((branch F i₀ E t h (regular_one S) (regular_zero S) *
       branch F i₀ E s h hm (regular_zero S) -
       branch F i₀ E s h hm (regular_zero S) *
       branch F i₀ E t h (regular_one S) (regular_zero S)) (probe (chart F i₀) A hx m ψ)).val A) =
      (h:ℂ)^2 • (m (M x • skew (F t) (F s) A x +
        (jet A x).2 (cross (F t) (F s) (jet A x) (fderiv ℝ M x))) • ψ) := by
  refine (probe_bracket h (point F i₀ t (regular_one S) (regular_zero S))
    (point F i₀ s hm (regular_zero S)) hg hx m ψ).trans ?_
  rw [mixed_change (f:=F t) (g:=F s) (hg.regular.smoothAt hx)
    (hg.mem hx t) (hg.mem hx s) ((hm.smoothAt hx).differentiableAt (by simp))]

private theorem difference {R : Type*} [Ring R] (a b c d : R) :
    (a-b)*(c-d) - (c-d)*(a-b) =
    ((a*c-c*a)-(a*d-d*a)) - ((b*c-c*b)-(b*d-d*b)) := by
  simp only [sub_mul,mul_sub]
  abel

theorem contrast_probe (hg : Good (chart F i₀) S A) (hx : x ∈ S)
    (hm : Regular S ℝ M) (m : V →L[ℝ] ℝ) (ψ : E) :
    (((contrast F i₀ E h (regular_one S) (regular_zero S) *
       contrast F i₀ E h hm (regular_zero S) -
       contrast F i₀ E h hm (regular_zero S) *
       contrast F i₀ E h (regular_one S) (regular_zero S)) (probe (chart F i₀) A hx m ψ)).val A) =
      (h:ℂ)^2 •
        (m ((jet A x).2 (response (F false) (F true) (jet A x) (fderiv ℝ M x))) • ψ) := by
  let J := fun L : Module.End ℂ ↥(domain (chart F i₀) S E) => (L (probe (chart F i₀) A hx m ψ)).val A
  refine (congrArg J (difference (branch F i₀ E false h (regular_one S) (regular_zero S))
    (branch F i₀ E true h (regular_one S) (regular_zero S))
    (branch F i₀ E false h hm (regular_zero S))
    (branch F i₀ E true h hm (regular_zero S)))).trans ?_
  have hj (L M : Module.End ℂ ↥(domain (chart F i₀) S E)) : J (L-M) = J L - J M := rfl
  rw [hj]
  conv_lhs => lhs; rw [hj]
  conv_lhs => rhs; rw [hj]
  unfold J
  rw [two_branches F i₀ h _ _ hg, two_branches F i₀ h _ _ hg,
    two_branches F i₀ h _ _ hg,two_branches F i₀ h _ _ hg,
    response_cross (f:=F false) (g:=F true)
      (z:=jet A x) (hg.mem hx false) (hg.mem hx true) (fderiv ℝ M x)]
  rw [← smul_sub,← smul_sub,← smul_sub,← sub_smul,← sub_smul,← sub_smul,← map_sub,← map_sub,
    ← map_sub]
  apply congrArg ((h:ℂ)^2 • ·)
  apply congrArg (fun c : ℝ => c • ψ)
  apply congrArg m
  simp only [skew,map_sub,smul_sub]
  abel

/-- Exact on the full section domain. The two factors can be detected
independently by a fiber vector and a centered coordinate test. -/
theorem anomaly_probe (Q : Op E) (hg : Good (chart F i₀) S A) (hx : x ∈ S)
    (hm : Regular S ℝ M) (m : V →L[ℝ] ℝ) (ψ : E) :
    (anomaly F i₀ Q h (regular_one S) (regular_zero S)
      hm (regular_zero S) (probe (chart F i₀) A hx m ψ)).val A =
    -((h:ℂ)^2 •
      ((m ((jet A x).2 (response (F false) (F true) (jet A x) (fderiv ℝ M x))):ℂ) •
        (Q-Q*Q) ψ)) := by
  rw [factor,LinearMap.neg_apply,Module.End.mul_apply,Submodule.coe_neg,Pi.neg_apply,post_apply,
    contrast_probe F i₀ h hg hx,← Complex.coe_smul,map_smul,map_smul]

#print axioms contrast_probe
#print axioms anomaly_probe
end ADM.Slice.Multi
