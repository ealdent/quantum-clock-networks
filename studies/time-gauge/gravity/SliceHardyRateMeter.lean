import SliceHardyRateCut

/-! # Uniform norm control of the increment of one real shear multiplier -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Shift Pair
open scoped Topology ContDiff InnerProductSpace BoundedContinuousFunction
open Quantum.TorusAtlas (Atlas)
open Quantum.Motion (Launch)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {s c a T ε p t r : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

/-- A universal coefficient independent of the atlas, launch and window. -/
def rateFactor : ℝ := 4 * cut_lipschitz.choose

theorem rateFactor_pos : 0 < rateFactor :=
  mul_pos (by norm_num) cut_lipschitz.choose_spec.1

variable (q : Launch u a j p T ε γ)

theorem shear_increment (r t : ℝ) :
    ‖Family.shear q t - Family.shear q r‖ ≤
      rateFactor * Quantum.Motion.Readout.speed u a j p * |t-r| := by
  let v := Quantum.Motion.Readout.speed u a j p
  have hv : 0 < v := Quantum.Motion.Readout.speed_pos (Signal.radius_pos q) q.clock
  rw [Family.shear,Family.shear,Shift.view_multiplier,Shift.view_multiplier,← map_sub,
    Shift.multiplier_norm,BoundedContinuousFunction.norm_le_of_nonempty]
  intro η
  simp only [BoundedContinuousFunction.sub_apply,Shift.translated_apply,Shift.realSymbol_apply,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Function.comp_apply]
  refine (Signal.value_lip q _ _).trans ?_
  have he := cut_lipschitz.choose_spec.2 T q.duration (η+r) (η+t)
  rw [add_sub_add_left_eq_sub] at he
  exact (mul_le_mul_of_nonneg_left he (show 0 ≤ 4*v by positivity)).trans_eq
    (by unfold rateFactor v; ring)

theorem shear_lipschitz : ∃ C : ℝ, 0 < C ∧ ∀ r t : ℝ,
    ‖Family.shear q t - Family.shear q r‖ ≤ C * |t-r| :=
  ⟨_,mul_pos rateFactor_pos (Quantum.Motion.Readout.speed_pos
    (Signal.radius_pos q) q.clock),shear_increment q⟩

def symbol (u : Atlas s c) (a T : ℝ) (γ : ℝ → Quantum.TorusAtlas.State)
    (j : Fin 5) (t η : ℝ) : ℂ :=
  Signal.value u a T γ j (Family.cut T (η+t))

theorem shear_ae (t : ℝ) (ψ : H) :
    ⇑(Family.shear q t ψ) =ᵐ[volume] fun η => symbol u a T γ j t η * ψ η :=
  Shift.view_ae _ _ _ _ _

theorem shear_sub_ae (r t : ℝ) (ψ : H) :
    ⇑((Family.shear q t - Family.shear q r) ψ) =ᵐ[volume] fun η =>
      (symbol u a T γ j t η - symbol u a T γ j r η) * ψ η := by
  filter_upwards [Lp.coeFn_sub (Family.shear q t ψ) (Family.shear q r ψ),
    shear_ae q t ψ,shear_ae q r ψ] with η h ht hr
  rw [ContinuousLinearMap.sub_apply,h,Pi.sub_apply,ht,hr,sub_mul]

#print axioms shear_increment
#print axioms shear_lipschitz
#print axioms shear_ae
#print axioms shear_sub_ae

end ADM.Slice.Hardy
