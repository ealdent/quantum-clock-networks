import DiffJetGain

/-! # One additional jet order by a stationary outer substitution -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {k m n : ℕ} {x : E} {f f' : E → F} {g g' : F → G} {u u' : F → E} {v v' : G → E}

theorem Same.zero (e : f x = f' x) : Same 0 x f f' := by
  intro i hi
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
  ext z
  rw [iteratedFDeriv_zero_apply,iteratedFDeriv_zero_apply,e]

theorem Same.first (e : Same k x f f') (hk : 1 ≤ k) :
    fderiv ℝ f x = fderiv ℝ f' x := by
  ext z
  simpa only [iteratedFDeriv_one_apply] using
    congrArg (fun p : E [×1]→L[ℝ] F => p (fun _ => z)) (e 1 hk)

theorem Same.add {p p' : E → F} (hf : Same k x f f') (hp : Same k x p p')
    (a : ContDiffAt ℝ k f x) (a' : ContDiffAt ℝ k f' x)
    (b : ContDiffAt ℝ k p x) (b' : ContDiffAt ℝ k p' x) :
    Same k x (fun z => f z + p z) (fun z => f' z + p' z) := by
  intro i hi
  rw [iteratedFDeriv_add_apply' (a.of_le (by exact_mod_cast hi)) (b.of_le (by exact_mod_cast hi)),
    iteratedFDeriv_add_apply' (a'.of_le (by exact_mod_cast hi)) (b'.of_le (by exact_mod_cast hi)),
    hf i hi,hp i hi]

theorem term_zero (c : OrderedFinpartition n) (e : iteratedFDeriv ℝ c.length g (f x) = 0) :
    term x g f c = 0 := by
  ext v
  rw [term,e,OrderedFinpartition.compAlongOrderFinpartition_apply]
  rfl

/-- At a stationary outer point the highest inner derivative drops out. -/
theorem Same.advance (h : Same m x f f') (hg : ContDiffAt ℝ (m+1 : ℕ) g (f x))
    (hf : ContDiffAt ℝ (m+1 : ℕ) f x) (hf' : ContDiffAt ℝ (m+1 : ℕ) f' x)
    (hz : fderiv ℝ g (f x) = 0) : Same (m+1) x (g ∘ f) (g ∘ f') := by
  intro i hi
  have hg' : ContDiffAt ℝ (m+1 : ℕ) g (f' x) := h.value ▸ hg
  rw [chain hg hf hi,chain hg' hf' hi]
  apply sum_congr rfl
  intro c _
  by_cases hc : c.length = 1
  · have e : iteratedFDeriv ℝ c.length g (f x) = 0 := by
      rw [hc]
      ext v
      rw [iteratedFDeriv_one_apply,hz]
      rfl
    rw [term_zero c e]
    rw [h.value] at e
    rw [term_zero c e]
  · apply term_congr c (congrArg (iteratedFDeriv ℝ c.length g) h.value)
    intro j
    have b := block_bound c j
    have e := j.isLt
    exact h _ (by omega)

theorem Inverts.first (a : Inverts k x f u) (hk : 1 ≤ k) :
    (fderiv ℝ f x).comp (fderiv ℝ u (f x)) = ContinuousLinearMap.id ℝ F ∧
    (fderiv ℝ u (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E := by
  have df := a.forward.differentiableAt (by exact_mod_cast hk)
  have du := a.backward.differentiableAt (by exact_mod_cast hk)
  have dfu : DifferentiableAt ℝ f (u (f x)) := by rw [a.value]; exact df
  have l := a.left.first hk
  have r := a.right.first hk
  rw [fderiv_comp _ du df,fderiv_id] at l
  rw [fderiv_comp _ dfu du,a.value,fderiv_id] at r
  exact ⟨r,l⟩

theorem Inverts.invertible (a : Inverts k x f u) (hk : 1 ≤ k) :
    (fderiv ℝ f x).IsInvertible :=
  .of_inverse (a.first hk).1 (a.first hk).2

theorem Inverts.linear_inverse (a : Inverts k x f u) (hk : 1 ≤ k) :
    (fderiv ℝ f x).inverse = fderiv ℝ u (f x) :=
  ContinuousLinearMap.inverse_eq (a.first hk).1 (a.first hk).2

#print axioms Same.advance
#print axioms Inverts.invertible
#print axioms Inverts.linear_inverse
end ADM.DiffJet
