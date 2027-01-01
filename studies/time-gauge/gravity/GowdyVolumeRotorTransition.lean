import GowdyVolumeRotorPhysical
import GowdyVolumeRotorBounds

/-! # An orthogonal transition at fixed signed scale

The target state is the unit vector in the component of Cx orthogonal
to x. If Px is zero, the transition probability has initial quadratic
coefficient equal to the squared transverse norm divided by k².
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History MeasureTheory Filter ArealFourier VolumeProp
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem unitVector_inner (x : E) : ⟪unitVector x,x⟫_ℂ = (‖x‖ : ℂ) := by
  by_cases hx : x = 0
  · simp [hx]
  have hn : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  rw [unitVector,inner_smul_left,inner_self_eq_norm_sq_to_K]
  simp [sq,hn]

theorem unitVector_reject {x : E} (hx : x ≠ 0) (y : E) :
    ⟪unitVector (reject x y),x⟫_ℂ = 0 ∧
    ⟪unitVector (reject x y),y⟫_ℂ = (‖reject x y‖ : ℂ) := by
  constructor
  · rw [unitVector,inner_smul_left,reject_left hx,mul_zero]
  · rw [← unitVector_inner (reject x y),unitVector,inner_smul_left,inner_smul_left,
      reject_inner hx]

variable [CompleteSpace E] (B : Model E) {x : E} {k : ℝ}

def target (a : ℝ) (x : E) : E := unitVector (reject x (B.C a x))

def amplitude (k a : ℝ) (x : E) (t : ℝ) : ℂ := ⟪target B a x,U B k a t x⟫_ℂ

theorem amplitude_self (k a : ℝ) (hx : x ≠ 0) : amplitude B k a x a = 0 := by
  rw [amplitude,VolumeProp.self,target]
  exact (unitVector_reject hx _).1

theorem amplitude_rate (k a : ℝ) (hx : x ≠ 0) (hP : B.P a x = 0) :
    HasDerivAt (amplitude B k a x)
      (-Complex.I * ((k:ℂ)⁻¹ * (‖reject x (B.C a x)‖ : ℂ))) a := by
  have hd := coefficient_rate (derivative B k a a x) (target B a x)
  rw [VolumeProp.self,ham,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    hP,zero_add,← Complex.coe_smul,Complex.ofReal_inv,inner_smul_right,inner_smul_right,
    target,(unitVector_reject hx _).2] at hd
  exact hd

theorem transition_ratio (k a : ℝ) (hx : x ≠ 0) (hP : B.P a x = 0) :
    Tendsto (fun t => ‖amplitude B k a x t‖^2 / (t-a)^2) (𝓝[≠] a)
      (𝓝 (‖reject x (B.C a x)‖^2 / k^2)) := by
  have h := initial_square (amplitude_rate B k a hx hP) (amplitude_self B k a hx)
  rw [norm_mul,norm_neg,Complex.norm_I,one_mul,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    inv_mul_eq_div,div_pow,sq_abs] at h
  exact h

theorem transition_pos (hk : k ≠ 0) (a : ℝ) (hx : x ≠ 0) (hP : B.P a x = 0)
    (hC : ∀ z : ℂ, B.C a x ≠ z • x) :
    ∀ᶠ t in 𝓝[≠] a, 0 < ‖amplitude B k a x t‖^2 := by
  have hn := (amplitude_rate B k a hx hP).eventually_ne (c := 0)
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hk))
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (reject_ne hC)))))
  exact hn.mono fun _ ht => sq_pos_of_pos (norm_pos_iff.mpr ht)

def Transition (a : ℝ) (x : E) : Prop :=
  ‖target B a x‖ = 1 ∧ ⟪target B a x,x⟫_ℂ = 0 ∧
    ∀ k : ℝ, k ≠ 0 → amplitude B k a x a = 0 ∧
      Tendsto (fun t => ‖amplitude B k a x t‖^2 / (t-a)^2) (𝓝[≠] a)
        (𝓝 (‖reject x (B.C a x)‖^2 / k^2)) ∧
      ∀ᶠ t in 𝓝[≠] a, 0 < ‖amplitude B k a x t‖^2

theorem transition (a : ℝ) (hx : x ≠ 0) (hP : B.P a x = 0)
    (hC : ∀ z : ℂ, B.C a x ≠ z • x) : Transition B a x :=
  ⟨unitVector_norm (reject_ne hC),(unitVector_reject hx _).1,
    fun k hk => ⟨amplitude_self B k a hx,transition_ratio B k a hx hP,
      transition_pos B hk a hx hP hC⟩⟩


#print axioms unitVector_inner
#print axioms unitVector_reject
#print axioms target
#print axioms amplitude
#print axioms amplitude_self
#print axioms amplitude_rate
#print axioms transition_ratio
#print axioms transition_pos
#print axioms Transition
#print axioms transition
end ADM.Gowdy.VolumeRotor
