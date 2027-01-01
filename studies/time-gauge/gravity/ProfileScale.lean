import HalfVarianceMoment
import HalfDualProbe

/-! # Uniform metric dilation is a well-defined operator on any test algebra of homogeneous labels -/
noncomputable section
namespace ADM.Quantum.ProfileScale
open TorusSpace Wheeler HJ Weight
open HalfFock (P)
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

variable {G : L → Prop}

def Graded (G : L → Prop) := ∀ ⦃a⦄, G a → ∃ d : ℝ, Eigen a d

def scale : Module.End ℂ Wave := Complex.I • Calculus.D metricDilation

theorem scale_seed : scale seed = 0 := by
  have e : Calculus.D metricDilation seed = 0 := by
    apply Subtype.ext
    funext q
    rw [seed,Positivity.unit,Calculus.D_wave]
    change -Complex.I * Domain.amp _ _ _ q = 0
    simp [Domain.amp]
  rw [scale,LinearMap.smul_apply,e,smul_zero]

theorem scale_step {a : L} {d : ℝ} (e : Eigen a d) (p : Wave) :
    scale (mult a p) = (d:ℂ) • mult a p + mult a (scale p) := by
  have hm : mult (metricDilation.S a) p = (d:ℂ) • mult a p := by
    apply Subtype.ext
    funext z
    have v : region.calculus.value z (metricDilation.S a) = d * region.calculus.value z a := by
      rw [← ofLabel_eval,← scaleAt_label,e]
      rfl
    rw [mult_apply,v,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mult_apply,
      Complex.ofReal_mul,mul_assoc]
  have h := LinearMap.congr_fun (HJ.Oscillation.shift_mult metricDilation a) p
  rw [br_apply,LinearMap.smul_apply,hm] at h
  rw [scale,LinearMap.smul_apply,LinearMap.smul_apply,sub_eq_iff_eq_add.mp h,
    map_smul,smul_add,smul_smul Complex.I,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

variable (g : Graded G)
include g in
theorem scale_mem (p : domain G) : scale p.val ∈ domain G := by
  refine Weight.induction (fun q => scale q.val ∈ domain G) ?_ ?_ ?_ ?_ p
  · change scale seed ∈ _
    rw [scale_seed]
    exact (domain _).zero_mem
  · intro p q h k
    rw [Submodule.coe_add,map_add]
    exact (domain _).add_mem h k
  · intro c p h
    rw [Submodule.coe_smul_of_tower,map_smul]
    exact (domain _).smul_mem _ h
  · intro a ha q hq
    obtain ⟨d,e⟩ := g ha
    rw [insert_val,scale_step e]
    exact (domain _).add_mem ((domain _).smul_mem _ (mult_mem ha q.property)) (mult_mem ha hq)

def metricRate (g : Graded G) : Module.End ℂ (domain G) :=
  scale.restrict (p := domain G) (fun p hp => scale_mem g ⟨p,hp⟩)

theorem rate_start : metricRate g (start _) = 0 := Subtype.ext scale_seed

theorem rate_step {a : L} (ha : G a) {d : ℝ} (e : Eigen a d) (p : domain G) :
    metricRate g (Weight.insert ha p) =
      (d:ℂ) • Weight.insert ha p + Weight.insert ha (metricRate g p) :=
  Subtype.ext (scale_step e p.val)

#print axioms scale_seed
#print axioms scale_step
#print axioms scale_mem
#print axioms rate_step
end ADM.Quantum.ProfileScale
