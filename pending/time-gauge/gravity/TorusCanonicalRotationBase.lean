import TorusCanonicalBase

/-! Second quantization of equal angles on the two signed wave slots.
There is no shear angle, and the vacuum phase is exactly one. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open Pair (gain waveAngle)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

variable {i : Site} {j : AllMode} {μ : AllOcc} {x : Space} {θ φ : Site → ℝ}
  {s c t : ℝ} {A : Finset Site}

/-- One signed slot. -/
def slotAngle (θ : Site → ℝ) : AllMode → ℝ
  | .inl _ => 0
  | .inr (i,_) => θ i

def energy (θ : Site → ℝ) (μ : AllOcc) : ℝ := (μ.map (slotAngle θ)).sum

def rotor (r : ℝ) : ℂ := Complex.exp (-Complex.I * (r:ℂ))

theorem rotor_norm (r : ℝ) : ‖rotor r‖ = 1 := by
  simp [rotor,Complex.norm_exp]

theorem rotor_add (p q : ℝ) : rotor (p+q) = rotor p * rotor q := by
  rw [rotor,Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

theorem rotor_zero : rotor 0 = 1 := by simp [rotor]

theorem rotor_conj (r : ℝ) : conj (rotor r) = rotor (-r) := by
  rw [rotor,rotor,← Complex.exp_conj,map_mul,map_neg,Complex.conj_I,
    Complex.conj_ofReal,Complex.ofReal_neg,neg_neg,neg_mul_neg]

theorem energy_cons (θ : Site → ℝ) (j : AllMode) (μ : AllOcc) :
    energy θ (j ::ₘ μ) = slotAngle θ j + energy θ μ := by
  simp only [energy,Multiset.map_cons,Multiset.sum_cons]

private def spin (φ : AllOcc → ℝ) (x : Space) : Space :=
  ⟨fun μ => rotor (φ μ) * x μ,by
    apply memℓp_gen
    simpa only [norm_mul,rotor_norm,one_mul] using
      ((memℓp_gen_iff (p:=2) (by norm_num)).mp (lp.memℓp x))⟩

private theorem spin_inv (φ ψ : AllOcc → ℝ) (h : ∀ μ, φ μ + ψ μ = 0) (x : Space) :
    spin φ (spin ψ x) = x := by
  refine lp.ext (funext fun μ => ?_)
  change rotor (φ μ) * (rotor (ψ μ) * x μ) = x μ
  rw [← mul_assoc,← rotor_add,h,rotor_zero,one_mul]

def rotate (θ : Site → ℝ) : Motion where
  toFun := spin (energy θ)
  invFun := spin (-energy θ)
  left_inv := spin_inv _ _ (by simp)
  right_inv := spin_inv _ _ (by simp)
  map_add' x y := lp.ext (funext fun μ => mul_add (rotor (energy θ μ)) (x μ) (y μ))
  map_smul' z x := lp.ext (funext fun μ => mul_left_comm (rotor (energy θ μ)) z (x μ))
  norm_map' x := by
    have he (μ : AllOcc) : ‖spin (energy θ) x μ‖ = ‖x μ‖ := by
      change ‖rotor (energy θ μ) * x μ‖ = _
      rw [norm_mul,rotor_norm,one_mul]
    change ‖spin (energy θ) x‖ = ‖x‖
    rw [lp.norm_eq_tsum_rpow (by norm_num) (spin (energy θ) x),
      lp.norm_eq_tsum_rpow (by norm_num) x]
    simp only [he]

theorem rotate_apply (θ : Site → ℝ) (x : Space) (μ : AllOcc) :
    rotate θ x μ = rotor (energy θ μ) * x μ := rfl

theorem rotate_basis (θ : Site → ℝ) (μ : AllOcc) :
    rotate θ (basis AllMode μ) = rotor (energy θ μ) • basis AllMode μ := by
  refine lp.ext (funext fun ν => ?_)
  rw [rotate_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    ← basis_left (ι:=AllMode) ν,orthonormal_iff_ite.mp (basis AllMode).orthonormal]
  split
  · subst ν; rfl
  · simp

theorem rotate_vacuum (θ : Site → ℝ) :
    rotate θ AntiWick.Infinite.vacuum.val = AntiWick.Infinite.vacuum.val := by
  change rotate θ (basis AllMode 0) = _
  rw [rotate_basis,show energy θ 0 = 0 by simp [energy],rotor_zero,one_smul]
  rfl

theorem rotate_admissible (θ : Site → ℝ) : Admissible (rotate θ) where
  domain x := by
    simp only [regular_iff,rotate_apply,norm_mul,rotor_norm,one_mul]
  charge x := by
    have h (μ : AllOcc) : rotor (energy θ μ) ≠ 0 := Complex.exp_ne_zero _
    simp only [AntiWick.Infinite.mem_neutral,rotate_apply,mul_eq_zero,h,false_or]

theorem energy_add (θ φ : Site → ℝ) (μ : AllOcc) :
    energy (θ+φ) μ = energy θ μ + energy φ μ := by
  induction μ using Multiset.induction_on with
  | empty => simp [energy]
  | cons i μ ih =>
    have h : slotAngle (θ+φ) i = slotAngle θ i + slotAngle φ i := by
      rcases i with a|⟨i,d⟩ <;> simp [slotAngle]
    rw [energy_cons,h,ih,energy_cons,energy_cons]
    ring

theorem rotate_add (θ φ : Site → ℝ) (x : Space) :
    rotate (θ+φ) x = rotate θ (rotate φ x) := by
  refine lp.ext (funext fun μ => ?_)
  rw [rotate_apply,rotate_apply,rotate_apply,energy_add,rotor_add,mul_assoc]

#print axioms rotate_basis
#print axioms rotate_vacuum
#print axioms rotate_admissible
#print axioms rotate_add
end ADM.Quantum.Osgood.Quadratic.Canonical
