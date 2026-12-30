import ModularTime.Tangencies

/-! A direction at the constant line in the model span with its
squared modulus in that same span can only be a global phase. -/
namespace ModularTime.Traces
open Real Finset Set MeasureTheory Returns Unwrap Comparison
open scoped ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] {d : ℕ} {T S : J → ℝ} {o : J}
  {F : Dates.Sites d → ℝ} {B : Projection J} {i w : Dates.Sites d}

def closedUnderNeg (F : Dates.Sites d → ℝ) := ∀ i, ∃ j, F j = -F i

omit [Fintype J] in
theorem closed (h : closedUnderNeg F) {v : J → ℂ} (m : v ∈ hull F T) :
    (fun j => conj (v j)) ∈ hull F T := by
  induction m using Submodule.span_induction with
  | mem x e =>
    obtain ⟨i,rfl⟩ := e
    obtain ⟨l,f⟩ := h i
    have e : (fun j => conj (line F T i j)) = line F T l := by
      funext j
      simp [line,f,turn,neg_mul,mul_neg,phase_neg]
    rw [e]
    exact Submodule.subset_span (mem_range_self _)
  | zero => simp;exact (hull F T).zero_mem
  | add v w _ _ a b =>
    convert (hull F T).add_mem a b using 1
    funext j;simp
  | smul t v _ a =>
    convert (hull F T).smul_mem (conj t) a using 1
    funext j
    simp

open Submodule in
theorem projector (W : Submodule ℂ (J → ℂ)) :
    ∃ B : Projection J, (∀ v, B v = 0 ↔ v ∈ W) ∧ ∀ v, v-B v ∈ W := by
  obtain ⟨L,h⟩ := Submodule.exists_isCompl W
  refine ⟨h.symm.projection.toContinuousLinearMap,fun v =>
    h.symm.projection_apply_eq_zero_iff,fun v => ?_⟩
  rw [show v-h.symm.projection.toContinuousLinearMap v = h.projection v from
    sub_eq_of_eq_add (h.projection_add_projection_eq_self v).symm]
  exact h.projection_apply_mem v

theorem real_bound (c : cuts B F T) (h : closedUnderNeg F)
    (proj : ∀ v, v-B v ∈ hull F T) (v : J → ℂ) :
    ‖B (fun j => conj (v j))‖ ≤ ‖B‖*‖B v‖ := by
  have e := (c _).mpr (closed h (proj v))
  have z : (fun j => conj ((v-B v) j)) =
      (fun j => conj (v j))-(fun j => conj (B v j)) := by funext j;simp
  rw [z,map_sub] at e
  rw [sub_eq_zero.mp e]
  apply (B.le_opNorm _).trans
  exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun j => by simpa using norm_le_pi_norm (B v) j)) (norm_nonneg _)

theorem zero_only (c : cuts B F T) (n : Squares.noSquares (hull F T))
    {v : J → ℂ} (m : B v = 0) (fix : v o = 0)
    (a : normal (fun _ => 1) v = 0) (b : B (squares v) = 0) : v = 0 := by
  let u := fun j => (v j).im
  have h : (fun j => (u j:ℂ)) = (-Complex.I) • v := by
    funext j
    have re : (v j).re = 0 := by simpa [normal] using congrFun a j
    apply Complex.ext <;> simp [u,re]
  have p : (fun j => (u j:ℂ)^2) = squares v := by
    funext j
    have re : (v j).re = 0 := by simpa [normal] using congrFun a j
    rw [squares,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,re]
    simp [u,sq]
  have e := n u (by rw [h];exact (hull F T).smul_mem _ ((c _).mp m))
    (by rw [p];exact (c _).mp b)
  funext j
  have a' : (v j).re = 0 := by simpa [normal] using congrFun a j
  have b' : (v j).im = 0 := by simpa [u,fix] using e j o
  exact Complex.ext a' b'

end
end ModularTime.Traces
