import SliceDirectNormal
import SliceDirectOrder

/-! # The coordinate symbols are the actual multiplication normals -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Direct
open Family MeasureTheory Pair
open scoped BoundedContinuousFunction Classical

variable {b : Bundle} {S : Finset X} {T : ℝ → Surface → ℂ}
 {N M : X → ℝ} {B C : X → X} {a h : ℝ} {x : X} {A : Surface}

open Symbol
theorem principal_branch (b : Bundle) (h : ℝ) (hn : Regular S ℝ N) (A : Surface)
    (hx : x ∈ S) (i : TiltIndex) (r : ℝ) (R : Surface) (w : ↥(domain b.patch S ℂ)) :
    (field b h hn (regular_zero S) r (Symbol.mult (stable_coord b.patch ℂ A hx (component i)) w)).val R =
      coord id A x (component i) R • (field b h hn (regular_zero S) r w).val R +
      (-Complex.I * (h:ℂ) * (N x : ℂ)) • ((nAt b S R x i (b.p r) : ℂ) * w.val R) := by
  rw [field,generator,exact_symbol ℂ _ _ A hx (component i) R w]
  congr 1
  by_cases hg : Good b.patch S R
  · simp [principalValue,nAt,hg,hx,deform,Complex.ofReal_mul,smul_eq_mul,mul_assoc]
  · simp [principalValue,nAt,hg]

theorem leibniz (b : Bundle) (h : ℝ) (hn : Regular S ℝ N) (A : Surface)
    (hx : x ∈ S) (i : TiltIndex) :
    Leibniz (gen b h hn (regular_zero S)) (stable b A hx (component i))
      (fun R => coefficient h N x (normal b S R x i).toLinearMap) := by
  intro R w
  let D := bundleCore b S
  let L := atParam b h hn (regular_zero S)
  let p := coord id A x (component i) R
  let c := -Complex.I * (h:ℂ) * (N x : ℂ)
  let m := coordField b A hx (component i)
  obtain ⟨z,rfl⟩ := D.rep_surjective w
  rw [mult b A hx (component i),gen,← Module.End.mul_apply,← map_mul]
  change (D.act (L*m) (D.rep z)).val R =
    p • (D.act L (D.rep z)).val R + c • normal b S R x i ((D.rep z).val R)
  apply Lp.ext
  filter_upwards [D.act_ae (L*m) z R,
    Lp.coeFn_add (p • (D.act L (D.rep z)).val R) (c • normal b S R x i ((D.rep z).val R)),
    Lp.coeFn_smul p ((D.act L (D.rep z)).val R),
    Lp.coeFn_smul c (normal b S R x i ((D.rep z).val R)),D.act_ae L z R,
    normal_ae b S R x i ((D.rep z).val R),D.rep_ae z R] with r h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁,h₂,Pi.add_apply,h₃,h₄,Pi.smul_apply,Pi.smul_apply,h₅,h₆,h₇]
  exact principal_branch b h hn A hx i r R (z.val r)

theorem rule (b : Bundle) (h : ℝ) (hn : Regular S ℝ N) (A : Surface)
    {y : X} (hx : x ∈ S) (hy : y ∈ S) (i j : TiltIndex) :
    Rule (gen b h hn (regular_zero S))
      (stable b A hx (component i)) (stable b A hy (component j)) h N x y
      (fun R => (normal b S R x i).toLinearMap)
      (fun R => (normal b S R y j).toLinearMap) :=
  ⟨leibniz b h hn A hx i,leibniz b h hn A hy j⟩
#print axioms principal_branch
#print axioms leibniz
#print axioms rule

end Direct

end ADM.Slice
