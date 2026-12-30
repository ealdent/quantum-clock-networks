import TorusSignalEntry

/-! # Launch from the vacuum to a shear quantum plus two opposite waves -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
namespace Triple
variable (g : Fin 5) (j : Site)

def weight (z : Labels) := (shear g z * (plus j z * minus j z)).re

theorem weight_good : Good (weight g j) := by
  refine ((Good.slot (.inl g)).mul ((Good.slot (Gaussian.pos j)).mul
    (Good.slot (Gaussian.neg j)))).mono' ?_ ?_
  · unfold weight shear plus minus
    fun_prop
  intro z
  have h := Complex.abs_re_le_norm (shear g z * (plus j z * minus j z))
  rw [norm_mul,norm_mul] at h
  exact h

def witness (f : Labels → ℝ) := ∫ z, weight g j z * f z ∂law AllMode

theorem matrix_re {f : Labels → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    (matrix f (slot g j true true) (slot g j false false)).re = witness g j f := by
  change (∫ z, integrand g j f true false z ∂law AllMode).re = _
  rw [← RCLike.re_to_complex,← integral_re (integrand_int g j f hf hC true false)]
  unfold witness
  refine integral_congr_ae (ae_of_all _ (fun z => ?_))
  change (integrand g j f true false z).re = _
  simp [integrand,slot_coeff,weight,Complex.mul_re]

theorem erase (s : ℝ) {f : Labels → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    (∫ z, weight g j z * f (change g j s 0 z) ∂law AllMode) = 0 := by
  let w : AllMode → ℝ := fun i => if i = Gaussian.pos j then 1 else 0
  let F := f ∘ change g j s 0
  have hi : Invariant w F := by
    intro t z
    unfold F Function.comp
    congr 1
    funext i
    rcases i with i|⟨k,d⟩
    · simp [change,turn,Bargmann.phase,w,Gaussian.pos]
    by_cases e : k = j
    · simp [change,e]
    simp [change,turn,Bargmann.phase,w,Gaussian.pos,e]
  have h : matrix F (slot g j true true) (slot g j false false) = 0 := by
    by_contra hn
    have he := Infinite.selection hi hn
    simp [slot,pairOcc,w,Gaussian.pos,Gaussian.neg] at he
  change witness g j F = _
  rw [← matrix_re g j (hf.comp (clipped_meas g j s 0)) (fun z => hC _),h]
  rfl

theorem weight_change (s : ℝ) {t : ℝ} (ht : t = 1 ∨ t = -1) (z : Labels) :
    weight g j (change g j s t z) = s * weight g j z := by
  rcases ht with rfl|rfl <;>
    simp [weight,shear,plus,minus,change,Complex.real_smul,mul_assoc]

#print axioms matrix_re
#print axioms erase
end Triple
end ADM.Quantum.AntiWick.Infinite.Signal
