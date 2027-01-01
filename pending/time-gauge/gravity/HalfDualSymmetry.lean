import HalfDualPair
import HalfDualBridge

/-!
# Spatially symmetric realizations lose the entire low ideal

No boundedness, positivity of a functional, or symmetric realization of
a Hamiltonian is required. Only one axis of spatial tests is used.
-/
noncomputable section
namespace ADM.Quantum.Half.Dual
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 245000
set_option maxHeartbeats 1200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {G : L → Prop}

def Stable.axis (s : Stable G) (u : R) : Module.End ℂ (domain G) :=
  (deriv u).restrict (p:=domain G) (s.shift u)

theorem Stable.orthogonal (s : Stable G) (A B : domain G →ₗ[ℂ] E)
    (h : ∀ u p q, ⟪A (s.axis u p),B q⟫_ℂ + ⟪A p,B (s.axis u q)⟫_ℂ = 0)
    {a : L} (ha : Low a) (p q : domain G) :
    ⟪A (Weight.insert (s.low ha) p),B q⟫_ℂ = 0 := by
  obtain ⟨M,hm⟩ := LinearMap.exists_extend A
  obtain ⟨N,hn⟩ := LinearMap.exists_extend B
  have ma (p : domain G) : M p.val = A p := LinearMap.congr_fun hm p
  have nb (p : domain G) : N p.val = B p := LinearMap.congr_fun hn p
  have e : Balanced G M N := by
    intro u x y hx hy
    have d := h u ⟨x,hx⟩ ⟨y,hy⟩
    simp only [← ma,← nb] at d
    exact d
  rw [← ma,← nb]
  exact e.orthogonal s ha p q

theorem Stable.null (s : Stable G) (J : domain G →ₗ[ℂ] E)
    (h : ∀ u p q, ⟪J (s.axis u p),J q⟫_ℂ + ⟪J p,J (s.axis u q)⟫_ℂ = 0)
    {a : L} (ha : Low a) (p : domain G) : J (Weight.insert (s.low ha) p) = 0 :=
  inner_self_eq_zero.mp (s.orthogonal J J h ha p (Weight.insert (s.low ha) p))

variable {u : Interaction} {Λ : ℝ} (s : Reference (effective u Λ))

theorem half_axis (f : R) (p : Tests u Λ) :
    (half_stable s).axis f p = Complex.I • spatialOp s (Algebraic.axisX f) p := rfl

theorem spatial_orthogonal (A B : Tests u Λ →ₗ[ℂ] E)
    (hd : ∀ X p q, ⟪A (spatialOp s X p),B q⟫_ℂ = ⟪A p,B (spatialOp s X q)⟫_ℂ)
    {a : L} (ha : Low a) (p q : Tests u Λ) :
    ⟪A (Weight.insert (Or.inl ha) p),B q⟫_ℂ = 0 := by
  apply (half_stable s).orthogonal A B _ ha p q
  intro f x y
  rw [half_axis,half_axis,map_smul,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_I,hd,neg_mul,neg_add_cancel]

theorem spatial_null (J : Tests u Λ →ₗ[ℂ] E)
    (hd : ∀ X p q, ⟪J (spatialOp s X p),J q⟫_ℂ = ⟪J p,J (spatialOp s X q)⟫_ℂ)
    {a : L} (ha : Low a) (p : Tests u Λ) :
    J (Weight.insert (Or.inl ha) p) = 0 :=
  inner_self_eq_zero.mp (spatial_orthogonal s J J hd ha p (Weight.insert (Or.inl ha) p))

theorem low_all {ℓ : State u Λ} (h : Spatial s ℓ) {a : L} (ha : Low a) (p : Tests u Λ) :
    ℓ (Weight.insert (Or.inl ha) p) = 0 := by
  apply spatial_null s ℓ _ ha p
  intro X q v
  rw [h,h,inner_zero_left,inner_zero_right]

theorem low_words {ℓ : State u Λ} (h : Spatial s ℓ) {a : L} (ha : Low a) (p : domain Low) :
    ℓ (Weight.insert (Or.inl ha : Allowed (effective u Λ) a)
      ⟨p.val,domain_mono (fun _ => Or.inl) p.property⟩) = 0 :=
  low_all s h ha _

#print axioms Stable.orthogonal
#print axioms Stable.null
#print axioms spatial_orthogonal
#print axioms spatial_null
#print axioms low_all
#print axioms low_words
end ADM.Quantum.Half.Dual
