import ShearGeometryPull

/-! # The shear group translates the sampled harmonic coefficients
For a fixed outer angle the change of integration variable is a constant
translation of the innermost circle. All transverse dependence survives.
-/
noncomputable section
namespace ADM.Quantum.Shear
open TorusSpace HJ Real MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 225000

def slide (P : Profile) (s : ℝ) (x : Point) := x + (s*P.g (x 0)) • axis 2

theorem slide_smooth (P : Profile) (s : ℝ) : ContDiff ℝ ∞ (slide P s) :=
  contDiff_id.add ((contDiff_const.mul
    (P.smooth.comp (contDiff_apply ℝ ℝ (0:I)))).smul contDiff_const)

theorem slide_period (P : Profile) (s : ℝ) (i : I) (x : Point) :
    slide P s (x + (2*π) • axis i) = slide P s x + (2*π) • axis i := by
  have k : P.g ((x + (2*π) • axis i) 0) = P.g (x 0) := by
    by_cases hi : i = 0 <;> simp [axis,hi,P.periodic _]
  rw [slide,k,slide,add_right_comm]

theorem flipped_slide (P : Profile) (s : ℝ) (x : Point) :
    flipped (slide P s x) = flow P s (flipped x) := by
  funext i
  fin_cases i <;> simp [flipped,slide,flow,axis]

def slideField (P : Profile) (s : ℝ) (f : R) : R :=
  ⟨fun x => eval (slide P s x) f,(smooth f).comp (slide_smooth P s),by
    intro i x
    dsimp only
    rw [slide_period]
    exact periodic f i _⟩

theorem slide_eval (P : Profile) (s : ℝ) (f : R) (x : Point) :
    eval x (slideField P s f) = eval (slide P s x) f := rfl

theorem sample_pull (P : Profile) (s : ℝ) (z : Q) :
    sample (pull P s z) = slideField P s (sample z) + s • slope P := by
  apply eval_ext
  intro x
  rw [map_add,map_smul,smul_eq_mul,slide_eval,sample_eval,sample_eval,pull_q,
    tensor_ratio_entry,tensor_entry,map_add,map_mul,move_eval,move_eval,rate_eval,
    flipped_slide,slope_eval]
  rw [add_div,mul_div_cancel_right₀ _ (entry_pos z _).ne']
  rfl

theorem slide_coordinates (P : Profile) (s a b c : ℝ) :
    slide P s ![a,b,c] = ![a,b,c+s*P.g a] := by
  funext i
  fin_cases i <;> simp [slide,axis]

theorem innermost (P : Profile) (s : ℝ) (f : R) (a b : ℝ) :
    (∫ c in (0:ℝ)..2*π, eval ![a,b,c] (slideField P s f)) =
    ∫ c in (0:ℝ)..2*π, eval ![a,b,c] f := by
  let h := fun t : ℝ => eval ![a,b,t] f
  have hc : Continuous h := (smooth f).continuous.comp
    (show Continuous (fun t : ℝ => (![a,b,t] : Point)) by
      rw [continuous_pi_iff]
      intro i
      fin_cases i <;> simp <;> fun_prop)
  have hp : Function.Periodic h (2*π) := by
    intro t
    have e : (![a,b,t+2*π] : Point) = ![a,b,t] + (2*π) • axis 2 := by
      funext i
      fin_cases i <;> simp [axis]
    simp only [h,e,periodic f 2 _]
  simp_rw [slide_eval,slide_coordinates]
  change (∫ c in (0:ℝ)..2*π, h (c+s*P.g a)) = ∫ c in (0:ℝ)..2*π, h c
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π)]
  exact VolumeLaw.periodic_integral hc hp _

theorem avg_slide (P : Profile) (s : ℝ) (f : R) : avg (slideField P s f) = avg f := by
  rw [avg_apply,avg_apply]
  simp_rw [innermost]

theorem slide_mode (P : Profile) (s : ℝ) (n : ℕ) (f : R) :
    mode n * slideField P s f = slideField P s (mode n * f) := by
  apply eval_ext
  intro x
  rw [map_mul,slide_eval,slide_eval,map_mul,mode_eval,mode_eval]
  simp [slide,axis]

theorem sample_shift (P : Profile) (s : ℝ) (z : Q) (n : ℕ) :
    avg (mode n * sample (pull P s z)) = avg (mode n * sample z) + s * avg (mode n * slope P) := by
  rw [sample_pull,mul_add,slide_mode,mul_smul_comm,map_add,avg_slide,map_smul,smul_eq_mul]

#print axioms sample_pull
#print axioms avg_slide
#print axioms sample_shift
end ADM.Quantum.Shear
