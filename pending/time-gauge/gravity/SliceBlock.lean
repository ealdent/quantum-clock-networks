import SliceBlockProducts

/-! # Full-action cost of cancellation in the compressed corner -/
noncomputable section
namespace ADM.Slice.Block
open Pair ContinuousLinearMap
open Reduction (Fixed Moves)
open scoped InnerProduct InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1200000

variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {U : X → F →ₗᵢ[ℂ] F}

variable [CompleteSpace E] [CompleteSpace F]
  {G H : Op E} {B C : E →L[ℂ] F}

/-- The second component survives even if the entire compressed
commutator vanishes. The norm of the two outputs adds in squares. -/
theorem comm_sq (G H : Op E) (B C : E →L[ℂ] F) (v : E) :
    let K := A G B * A H C - A H C * A G B
    ‖K (J E F v)‖^2 = ‖compress (J E F) K v‖^2 + ‖B (H v) - C (G v)‖^2 := by
  intro K
  have h : (K (J E F v)).ofLp.2 = B (H v) - C (G v) := by
    simp only [K,sub_apply,mul_apply,A_J]
    rfl
  rw [compress_apply,J_adj,← h,WithLp.prod_norm_sq_eq_of_L2]
  rfl

open Set
private theorem orbit_price (hU : ∀ y, (∀ d, U d y = y) → y = 0) {b : X → F}
    (hb : ∀ d y, U d (b y) = b (d+y)) (a : F) (x : X) {R : ℝ}
    (h : ∀ y, ‖a-b y‖^2 ≤ R) : ‖a‖^2 + ‖b x‖^2 ≤ R := by
  obtain ⟨w,hw,hf⟩ := Reduction.fixed_point hb
  rw [hU w hf] at hw
  let S := {v : F | ‖a‖^2 + ‖b x‖^2 - R ≤ 2 * (⟪a,v⟫_ℂ).re}
  have hc : Convex ℝ S := by
    intro u hu v hv s t hs ht hst
    simp only [S,mem_setOf_eq] at hu hv ⊢
    rw [inner_add_right,inner_smul_right_eq_smul,inner_smul_right_eq_smul,
      Complex.add_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hu hs,mul_le_mul_of_nonneg_left hv ht,
      congrArg (fun r => r*(‖a‖^2+‖b x‖^2-R)) hst]
  have hcl : IsClosed S := isClosed_le continuous_const (by fun_prop)
  have hs : range b ⊆ S := by
    rintro _ ⟨y,rfl⟩
    have he : ‖b y‖ = ‖b x‖ := by simpa only [hb,sub_add_cancel] using (U (y-x)).norm_map (b x)
    have hi := h y
    rw [norm_sub_sq (𝕜:=ℂ),he] at hi
    change ‖a‖^2 - 2 * (⟪a,b y⟫_ℂ).re + ‖b x‖^2 ≤ R at hi
    simp only [S,mem_setOf_eq]
    linarith
  have hz := closure_minimal (convexHull_min hs hc) hcl hw
  simpa [S] using hz

/-- Even with zero compressed bracket, a uniform bound on the full
action over translates pays for both auxiliary products. -/
theorem full_price {C : X → E →L[ℂ] F}
    (hU : ∀ y, (∀ d, U d y = y) → y = 0)
    (hc : ∀ d y v, U d (C y v) = C (d+y) v)
    (v : E) (x : X) {R : ℝ}
    (h : ∀ y, ‖(A G B * A H (C y) - A H (C y) * A G B) (J E F v)‖^2 ≤ R) :
    ‖B (H v)‖^2 + ‖C x (G v)‖^2 ≤ R := by
  apply orbit_price hU (b:=fun y => C y (G v)) (fun d y => hc d y _) _ x
  intro y
  have hy := h y
  rw [comm_sq] at hy
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans hy

/-- Same-time failure can be detected on any input for which B(x)Gv
is nonzero. No continuity or choice of Haar measure is needed. -/
theorem equal_time {B : X → E →L[ℂ] F}
    (hU : ∀ y, (∀ d, U d y = y) → y = 0)
    (hb : ∀ d x v, U d (B x v) = B (d+x) v)
    (G : Op E) (v : E) (x : X) {R : ℝ} (hr : R < 2*‖B x (G v)‖^2) :
    ∃ y, R < ‖(A G (B x) * A G (B y) - A G (B y) * A G (B x)) (J E F v)‖^2 := by
  by_contra! h
  apply hr.not_ge
  rw [two_mul]
  exact full_price hU hb v x h

theorem equal_time_forces {B : X → E →L[ℂ] F}
    (hU : ∀ y, (∀ d, U d y = y) → y = 0)
    (hb : ∀ d x v, U d (B x v) = B (d+x) v)
    {x : X} (h : ∀ y, Commute (A G (B x)) (A G (B y))) :
    B x ∘L G = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change B x (G v) = 0
  by_contra hne
  obtain ⟨y,hy⟩ := equal_time hU hb G v x
    (mul_pos (by norm_num : (0:ℝ) < 2) (pow_pos (norm_pos_iff.mpr hne) 2))
  rw [(h y).eq,sub_self,zero_apply,norm_zero] at hy
  norm_num at hy

#print axioms equal_time_forces
#print axioms comm_sq
#print axioms full_price
#print axioms equal_time
#print axioms comm_zero
end ADM.Slice.Block
