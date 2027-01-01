import TorusPressureSmall

/-! # Uniform domination by three complex coordinates -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Pressure
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

theorem component {x R : ℝ} (hx : |x| ≤ R) (y : State) (t : ℝ) :
    ‖(factor t * x) • y‖ ≤ ‖y‖ * R := by
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (factor_pos t),mul_comm ‖y‖]
  have he := mul_le_mul_of_nonneg_right (factor_le t) (abs_nonneg x)
  exact mul_le_mul_of_nonneg_right (he.trans ((one_mul _).le.trans hx)) (norm_nonneg y)

theorem add_bounds {x y : State} {A B R : ℝ} (hx : ‖x‖ ≤ A*R) (hy : ‖y‖ ≤ B*R) :
    ‖x+y‖ ≤ (A+B)*R := by rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add hx hy)

def hs (ρ : TorusQuantum.Width) (g : Fin 5) :=
  ‖Signal.shearQ ρ g‖ + ‖Signal.shearP ρ g‖
def ws (b : ScaleTT.Frame) (j : Site) :=
  ‖Signal.waveQ b j 0‖ + ‖Signal.waveQ b j 1‖ + ‖Signal.waveP b j 0‖ + ‖Signal.waveP b j 1‖

theorem small_shear (ha : 0 < a) (g : Fin 5) {m C : ℝ} (hm : 0 < m)
    (hC : hs ρ g ≤ C) (z : Labels) :
    ‖h (s:=s) b ρ ha g m z‖ ≤ C*m*‖Signal.shear g z‖ := by
  rw [shear_eq,norm_smul,Real.norm_eq_abs,abs_of_pos hm,mul_comm C,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm.le
  apply le_trans _ (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  exact add_bounds (component (Complex.abs_re_le_norm _) _ _)
    (component (Complex.abs_im_le_norm _) _ _)

theorem small_wave (ha : 0 < a) (j : Site) {m C : ℝ} (hm : 0 < m)
    (hC : ws b j ≤ C) (z : Labels) :
    ‖w (s:=s) b ρ ha j m z‖ ≤ C*m*(‖Signal.plus j z‖+‖Signal.minus j z‖) := by
  have ha' : ‖sumLabel z j‖ ≤ ‖Signal.plus j z‖+‖Signal.minus j z‖ := norm_add_le _ _
  have hb' : ‖diffLabel z j‖ ≤ ‖Signal.plus j z‖+‖Signal.minus j z‖ := norm_sub_le _ _
  rw [wave_eq,norm_smul,Real.norm_eq_abs,abs_of_pos hm,mul_comm C,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm.le
  apply le_trans _ (mul_le_mul_of_nonneg_right hC (by positivity))
  exact add_bounds (add_bounds (add_bounds
    (component ((Complex.abs_re_le_norm _).trans ha') _ _)
    (component ((Complex.abs_im_le_norm _).trans hb') _ _))
    (component ((Complex.abs_im_le_norm _).trans ha') _ _))
    (component ((abs_neg _).le.trans ((Complex.abs_re_le_norm _).trans hb')) _ _)

#print axioms small_shear
#print axioms small_wave

end ADM.Quantum.TorusAtlas.Clip.Pressure
