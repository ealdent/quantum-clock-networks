import TorusSharpSpectatorBase
import TorusSharpRotate

/-! # Both physical quadratures and their sharp number-state limits on each sector -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick (basis Fock)
open AntiWick.Infinite (AllMode AllOcc neutral momentum ket ket_unit vacuum)
open AntiWick.Infinite (neutral_closed basis_mem)
open Osgood (Detector Probe Spectator Tail fill fill_basis)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

private theorem adjoint_fill (i : Fin 5) (μ : Occ) (y : Fock AllMode) (x : Fock Unit) :
    ⟪Osgood.slice (outside i μ) y,x⟫_ℂ = ⟪y,fill (outside i μ) x⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left (fill (outside i μ)).toContinuousLinearMap x y

/-- The same insertion intertwines every bounded one-mode real symbol. -/
theorem spectator_detector (i : Fin 5) (μ : Occ) (f : (Unit → ℂ) → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, |f z| ≤ C) (A : Detector) (hA : ∀ z, A.value z = f (z ∘ port i))
    (x : Fock Unit) :
    A.act (spectator i μ x) = spectator i μ (AntiWick.operator f hf hC x) := by
  let F : Probe Unit := ⟨f,hf,C,hC⟩
  have hl : A.Lifts (port i) F := hA
  have ht : Spectator (port i) (AntiWick.operator f hf hC) A.op := by
    rw [hl.op_eq]
    exact Spectator.of_basis fun a b ν ξ =>
      AntiWick.Infinite.operator_tensor (port i) f hf hC ν ξ a.val b.val a.property b.property
  apply Subtype.ext
  change A.op (fill (outside i μ) x) = fill (outside i μ) (AntiWick.operator f hf hC x)
  refine ext_inner_left ℂ fun y => ?_
  rw [← ContinuousLinearMap.adjoint_inner_left,A.toProbe.symmetric.adjoint_eq,
    ← adjoint_fill,ht (outside i μ),← adjoint_fill,
    ← ContinuousLinearMap.adjoint_inner_left (AntiWick.operator f hf hC),
    (AntiWick.operator_selfAdjoint f hf hC).adjoint_eq]

variable {f : ℝ → ℝ} {C : ℝ}

theorem spectator_real (i : Fin 5) (μ : Occ) (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (A : Detector) (hA : ∀ z, A.value z = f (z (.inl i)).re) (x : Fock Unit) :
    A.act (spectator i μ x) = spectator i μ (quant hf hC x) :=
  spectator_detector i μ (fun y => f (y ()).re)
    (hf.measurable.comp (Complex.continuous_re.measurable.comp (measurable_pi_apply ())))
    (fun y => hC (y ()).re) A hA x

theorem spectator_imag (i : Fin 5) (μ : Occ) (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (A : Detector) (hA : ∀ z, A.value z = f (z (.inl i)).im) (x : Fock Unit) :
    A.act (spectator i μ x) = spectator i μ (imagQuant hf hC x) :=
  spectator_detector i μ (fun y => f (y ()).im)
    (hf.measurable.comp (Complex.continuous_im.measurable.comp (measurable_pi_apply ())))
    (fun y => hC (y ()).im) A hA x

private theorem ladder_eq (n : ℕ) :
    ladder n = amp (n + 1) • number (n+1) + amp n • number (n-1) := by
  simp only [ladder,amp,Nat.cast_add,Nat.cast_one]

private theorem rot_number (n : ℕ) :
    rot (number n) = Complex.I ^ n • number n := by
  rw [number,rot_basis,Multiset.card_replicate]

private theorem phase_pred (n : ℕ) :
    amp n * Complex.I ^ (n-1) = Complex.I ^ n * (-Complex.I) * amp n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ,mul_assoc (Complex.I^n),mul_neg,Complex.I_mul_I,
      neg_neg,mul_one,mul_comm]

theorem spectator_ladder (i : Fin 5) (μ : Occ) :
    spectator i μ (ladder (num i μ)) = (2 : ℂ) • j (Q i (e μ)) := by
  rw [ladder_eq,map_add,map_smul,map_smul,spectator_succ,spectator_pred,
    Q,LinearMap.smul_apply,LinearMap.add_apply,map_smul,smul_smul]
  norm_num
  rw [lower_e,raise_e,map_smul,map_smul,add_comm]

theorem spectator_rot_ladder (i : Fin 5) (μ : Occ) :
    spectator i μ (rot (ladder (num i μ))) =
      Complex.I ^ (num i μ) • j (P 1 i (e μ)) := by
  simp only [ladder_eq,map_add,map_smul,rot_number,spectator_succ,spectator_pred,
    P,LinearMap.smul_apply,LinearMap.sub_apply,lower_e,raise_e,map_sub,Complex.ofReal_one,
    mul_one,smul_smul,phase_pred,pow_succ]
  module

/-- The sector is independent of both the meter function and the quadrature. -/
theorem exists_spectator (i : Fin 5) (μ : Occ) :
    ∃ V : Fock Unit →ₗᵢ[ℂ] ↥neutral,
      V (number (num i μ)) = j (e μ) ∧
      V (ladder (num i μ)) = (2 : ℂ) • j (Q i (e μ)) ∧
      V (rot (ladder (num i μ))) = Complex.I ^ (num i μ) • j (P 1 i (e μ)) ∧
      (∀ {g : ℝ → ℝ} {c : ℝ} (hg : Continuous g) (hc : ∀ x, |g x| ≤ c)
        (A : Detector), (∀ z, A.value z = g (z (.inl i)).re) →
          ∀ x : Fock Unit, A.act (V x) = V (quant hg hc x)) ∧
      (∀ {g : ℝ → ℝ} {c : ℝ} (hg : Continuous g) (hc : ∀ x, |g x| ≤ c)
        (A : Detector), (∀ z, A.value z = g (z (.inl i)).im) →
          ∀ x : Fock Unit, A.act (V x) = V (imagQuant hg hc x)) :=
  ⟨spectator i μ,spectator_number i μ,spectator_ladder i μ,spectator_rot_ladder i μ,
    fun hg hc A ha x => spectator_real i μ hg hc A ha x,
    fun hg hc A ha x => spectator_imag i μ hg hc A ha x⟩

#print axioms exists_spectator
#print axioms spectator_detector
#print axioms spectator_real
#print axioms spectator_imag
#print axioms spectator_ladder
#print axioms spectator_rot_ladder

end ADM.Quantum.Sharp.Free
