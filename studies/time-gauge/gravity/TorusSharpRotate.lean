import TorusSharpDiagonal
import TorusAntiWickRotate

/-! # A quarter-turn of the one-mode anti-Wick detector -/
noncomputable section
namespace ADM.Quantum.Sharp
open MeasureTheory AntiWick
open scoped Real InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 780000

/-- A unit phase on each particle, acting on the entire square-summable space. -/
private def spin (z : ℂ) (hz : ‖z‖ = 1) (v : Fock Unit) : Fock Unit :=
  ⟨fun μ => z ^ μ.card * v μ,by
    apply memℓp_gen
    simpa only [norm_mul,norm_pow,hz,one_pow,one_mul] using
      ((memℓp_gen_iff (p:=2) (by norm_num)).mp (lp.memℓp v))⟩

private theorem spin_inv {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (e : z*w=1)
    (v : Fock Unit) : spin z hz (spin w hw v) = v := by
  refine lp.ext (funext fun μ => ?_)
  change z ^ μ.card * (w ^ μ.card * v μ) = v μ
  rw [← mul_assoc,← mul_pow,e,one_pow,one_mul]

private theorem spin_norm (z : ℂ) (hz : ‖z‖ = 1) (v : Fock Unit) :
    ‖spin z hz v‖ = ‖v‖ := by
  have he (μ : Multiset Unit) : ‖spin z hz v μ‖ = ‖v μ‖ := by
    change ‖z^μ.card * v μ‖ = _
    rw [norm_mul,norm_pow,hz,one_pow,one_mul]
  rw [lp.norm_eq_tsum_rpow (by norm_num) (spin z hz v),lp.norm_eq_tsum_rpow (by norm_num) v]
  simp only [he]

def rot : Fock Unit ≃ₗᵢ[ℂ] Fock Unit where
  toFun := spin Complex.I Complex.norm_I
  invFun := spin (-Complex.I) (by simp)
  left_inv := spin_inv (z:=-Complex.I) (by simp) Complex.norm_I (by simp)
  right_inv := spin_inv (w:=-Complex.I) Complex.norm_I (by simp) (by simp)
  map_add' v w := lp.ext (funext fun μ => mul_add (Complex.I^μ.card) (v μ) (w μ))
  map_smul' z v := lp.ext (funext fun μ => mul_left_comm (Complex.I^μ.card) z (v μ))
  norm_map' := spin_norm Complex.I Complex.norm_I

theorem rot_apply (v : Fock Unit) (μ : Multiset Unit) :
    rot v μ = Complex.I ^ μ.card * v μ := rfl

theorem rot_symm_apply (v : Fock Unit) (μ : Multiset Unit) :
    rot.symm v μ = (-Complex.I) ^ μ.card * v μ := rfl

private theorem spin_basis (z : ℂ) (hz : ‖z‖ = 1) (μ : Multiset Unit) :
    spin z hz (basis Unit μ) = z ^ μ.card • basis Unit μ := by
  refine lp.ext (funext fun ν => ?_)
  change z ^ ν.card * basis Unit μ ν = z ^ μ.card * basis Unit μ ν
  rw [← basis_left (ι:=Unit) ν,orthonormal_iff_ite.mp (basis Unit).orthonormal]
  split
  · subst ν; rfl
  · simp

theorem rot_basis (μ : Multiset Unit) :
    rot (basis Unit μ) = Complex.I ^ μ.card • basis Unit μ :=
  spin_basis Complex.I Complex.norm_I μ

theorem rot_symm_basis (μ : Multiset Unit) :
    rot.symm (basis Unit μ) = (-Complex.I) ^ μ.card • basis Unit μ :=
  spin_basis (-Complex.I) (by simp) μ

private theorem quarter_phase (z : Unit → ℂ) (i : Unit) :
    turn (fun _ => 1) (π/2) z i = Complex.I * z i := by
  simp only [turn,Bargmann.phase,mul_one,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I]

private theorem quarter_character (μ : Multiset Unit) :
    character (fun _ => 1) (π/2) μ = Complex.I ^ μ.card := by
  induction μ using Multiset.induction_on with
  | empty => simp [character]
  | cons i μ ih =>
    rw [Multiset.card_cons,pow_succ,← ih]
    simp only [character,Multiset.map_cons,Multiset.sum_cons,mul_add,mul_one,
      Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_div,Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
    ring

theorem rot_coherent (z : Unit → ℂ) :
    rot (coherent z) = coherent (turn (fun _ => 1) (π/2) z) := by
  refine lp.ext (funext fun μ => ?_)
  rw [rot_apply,coherent_apply,coherent_apply,phi_turn,quarter_character]

theorem rot_vector (z : ℂ) : rot (vector z) = vector (Complex.I*z) := by
  rw [vector,vector,rot_coherent]
  exact congrArg coherent (funext fun i => quarter_phase _ i)

variable {f : ℝ → ℝ} {C : ℝ} (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)

def imagQuant : Fock Unit →L[ℂ] Fock Unit :=
  AntiWick.operator (fun y : Unit → ℂ => f (y ()).im)
    (hf.measurable.comp (Complex.continuous_im.measurable.comp (measurable_pi_apply ())))
    (fun y => hC (y ()).im)

/-- Change variables by z ↦ iz in the weak matrix element. Both coherent
vectors rotate by the same unitary, and the new imaginary coordinate is
the old real one. -/
theorem rotate_quant (v : Fock Unit) :
    imagQuant hf hC (rot v) = rot (quant hf hC v) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨w,rfl⟩ := rot.surjective y
  rw [rot.inner_map_map,imagQuant,quant,operator_inner,operator_inner,
    ← integral_turn (fun _ : Unit => 1) (π/2)]
  refine integral_congr_ae ?_
  filter_upwards with z
  rw [← rot_coherent,rot.inner_map_map,rot.inner_map_map,quarter_phase]
  simp

theorem rotate_symm_quant (v : Fock Unit) :
    rot.symm (imagQuant hf hC v) = quant hf hC (rot.symm v) := by
  apply rot.injective
  rw [rot.apply_symm_apply,← rotate_quant,rot.apply_symm_apply]

#print axioms rot_apply
#print axioms rot_symm_apply
#print axioms rotate_symm_quant
#print axioms rot_basis
#print axioms rot_symm_basis
#print axioms rot_coherent
#print axioms rot_vector
#print axioms rotate_quant
end ADM.Quantum.Sharp
