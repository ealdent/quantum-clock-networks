import SliceBinaryGenProbe

/-! # The finite geometric commutator sees a difference of mixed inverse metrics -/
noncomputable section
namespace ADM.Slice.Sample.Binary
open Pair Filter
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Finset X} {x : X} {A : Surface} {f g : Frame} {z : Jet}

def ratio (f g : Frame) (z : Jet) : ℝ := -(f.g z.1 (f.n z) (g.n z))

/-- The inverse metric combination seen by a binary history contrast. -/
def response (f g : Frame) (z : Jet) (l : Cov) : X :=
  (1 - ratio f g z) • f.up z l + (1 - ratio g f z) • g.up z l

theorem response_cross (hf : z ∈ f.dom) (hg : z ∈ g.dom) (l : Cov) :
    response f g z l =
    (cross f f z l - cross f g z l) - (cross g f z l - cross g g z l) := by
  simp only [response,cross,ratio,f.unit z hf,g.unit z hg]
  module

variable {M : X → ℝ} (b : Direct.Bundle) (r : Bool → ℝ) (h : ℝ)

private theorem two_branches (t s : ℝ) (hg : Good b.patch S A) (hx : x ∈ S)
    (hm : Regular S ℝ M) (m : V →L[ℝ] ℝ) (ψ : E) :
    (((branch b E t h (regular_one S) (regular_zero S) *
       branch b E s h hm (regular_zero S) -
       branch b E s h hm (regular_zero S) *
       branch b E t h (regular_one S) (regular_zero S)) (probe b.patch A hx m ψ)).val A) =
      (h:ℂ)^2 • (m (M x • skew (b.chart t) (b.chart s) A x +
        (jet A x).2 (cross (b.chart t) (b.chart s) (jet A x) (fderiv ℝ M x))) • ψ) := by
  have h₁ := Direct.Bundle.move (b:=b) (r:=t)
    (Direction.deform (b.chart t) (regular_one S) (regular_zero S))
  have h₂ := Direct.Bundle.move (b:=b) (r:=s)
    (Direction.deform (b.chart s) hm (regular_zero S))
  refine (probe_bracket h h₁ h₂ hg hx m ψ).trans ?_
  rw [mixed_change (f:=b.chart t) (g:=b.chart s) (hg.regular.smoothAt hx)
    (hg.mem hx) (hg.mem hx) ((hm.smoothAt hx).differentiableAt (by simp))]

private theorem difference {R : Type*} [Ring R] (a b c d : R) :
    (a-b)*(c-d) - (c-d)*(a-b) =
    ((a*c-c*a)-(a*d-d*a)) - ((b*c-c*b)-(b*d-d*b)) := by
  simp only [sub_mul,mul_sub]
  abel

theorem contrast_probe (hg : Good b.patch S A) (hx : x ∈ S)
    (hm : Regular S ℝ M) (m : V →L[ℝ] ℝ) (ψ : E) :
    (((contrast b E r h (regular_one S) (regular_zero S) *
       contrast b E r h hm (regular_zero S) -
       contrast b E r h hm (regular_zero S) *
       contrast b E r h (regular_one S) (regular_zero S)) (probe b.patch A hx m ψ)).val A) =
      (h:ℂ)^2 •
        (m ((jet A x).2 (response (b.chart (r false)) (b.chart (r true)) (jet A x) (fderiv ℝ M x))) • ψ) := by
  let J := fun L : Module.End ℂ ↥(domain b.patch S E) => (L (probe b.patch A hx m ψ)).val A
  refine (congrArg J (difference (branch b E (r false) h (regular_one S) (regular_zero S))
    (branch b E (r true) h (regular_one S) (regular_zero S))
    (branch b E (r false) h hm (regular_zero S))
    (branch b E (r true) h hm (regular_zero S)))).trans ?_
  have hj (L M : Module.End ℂ ↥(domain b.patch S E)) : J (L-M) = J L - J M := rfl
  rw [hj]
  conv_lhs => lhs; rw [hj]
  conv_lhs => rhs; rw [hj]
  unfold J
  rw [two_branches b h _ _ hg, two_branches b h _ _ hg,
    two_branches b h _ _ hg,two_branches b h _ _ hg,
    response_cross (f:=b.chart (r false)) (g:=b.chart (r true))
      (z:=jet A x) (hg.mem hx) (hg.mem hx) (fderiv ℝ M x)]
  rw [← smul_sub,← smul_sub,← smul_sub,← sub_smul,← sub_smul,← sub_smul,← map_sub,← map_sub,
    ← map_sub]
  apply congrArg ((h:ℂ)^2 • ·)
  apply congrArg (fun c : ℝ => c • ψ)
  apply congrArg m
  simp only [skew,map_sub,smul_sub]
  abel

/-- Exact on the full section domain. The two factors can be detected
independently by a fiber vector and a centered coordinate test. -/
theorem anomaly_probe (Q : Op E) (hg : Good b.patch S A) (hx : x ∈ S)
    (hm : Regular S ℝ M) (m : V →L[ℝ] ℝ) (ψ : E) :
    (anomaly b Q r h (regular_one S) (regular_zero S)
      hm (regular_zero S) (probe b.patch A hx m ψ)).val A =
    -((h:ℂ)^2 •
      ((m ((jet A x).2 (response (b.chart (r false)) (b.chart (r true)) (jet A x) (fderiv ℝ M x))):ℂ) •
        (Q-Q*Q) ψ)) := by
  rw [factor,LinearMap.neg_apply,Module.End.mul_apply,Submodule.coe_neg,Pi.neg_apply,post_apply,
    contrast_probe b r h hg hx,← Complex.coe_smul,map_smul,map_smul]

#print axioms response_cross
#print axioms contrast_probe
#print axioms anomaly_probe
end ADM.Slice.Sample.Binary
