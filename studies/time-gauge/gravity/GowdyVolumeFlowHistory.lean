import GowdyVolumeFlowComparison

/-! # Restore the full signed-scale evolution -/
noncomputable section
namespace ADM.Gowdy.VolumeFlow
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 175000
set_option maxRecDepth 3000

open History MeasureTheory ArealWindow Set
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped ComplexConjugate
variable {c t : ℝ} {f : ℝ → Kin E} {u v x z : Kin E} {P C : E →L[ℂ] E}

variable [CompleteSpace E]
open VolumeProp
variable (A : Model E)

open ArealFree

/-- Restore the linear part −3k/4 of the log-area Hamiltonian. -/
def total (a b : ℝ) : Op (Kin E) :=
  ((dynamics A).U a b).trans (W 0 ((3:ℝ)/4*(b-a)))

theorem total_ae (a b : ℝ) (x : Kin E) :
    ⇑(total A a b x) =ᵐ[volume] fun k =>
      Weyl.phase ((3:ℝ)/4*(b-a)*k) • U A k a b (x k) := by
  change ⇑(W 0 ((3:ℝ)/4*(b-a)) ((dynamics A).U a b x)) =ᵐ[volume] _
  filter_upwards [W_ae 0 ((3:ℝ)/4*(b-a)) ((dynamics A).U a b x),
    dynamics_ae A a b x] with k h h'
  rw [h,zero_div,sub_zero,h']

theorem total_joint :
    Continuous (fun z : ℝ × ℝ × Kin E => total A z.1 z.2.1 z.2.2) := by
  have hc : Continuous (fun z : ℝ × ℝ × Kin E => ((0 : ℝ), (3:ℝ)/4*(z.2.1-z.1), (dynamics A).U z.1 z.2.1 z.2.2)) :=
    continuous_const.prodMk ((continuous_const.mul
      (continuous_snd.fst.sub continuous_fst)).prodMk (dynamics A).joint)
  change Continuous (fun z : ℝ × ℝ × Kin E => W 0 ((3:ℝ)/4*(z.2.1-z.1)) ((dynamics A).U z.1 z.2.1 z.2.2))
  have hw := (W_joint (E := E)).comp hc
  exact hw

def history : Dynamics (Kin E) where
  U := total A
  self a x := by
    apply Lp.ext
    filter_upwards [total_ae A a a x] with k h
    rw [h,sub_self,mul_zero,zero_mul,Weyl.phase_zero,one_smul,VolumeProp.self]
  comp a b c x := by
    apply Lp.ext
    filter_upwards [total_ae A a b x,total_ae A b c (total A a b x),
      total_ae A a c x] with k h h' h''
    rw [h',h,h'',map_smul,smul_smul,← Weyl.phase_add,VolumeProp.comp,
      show (3:ℝ)/4*(c-b)*k+(3:ℝ)/4*(b-a)*k = (3:ℝ)/4*(c-a)*k by ring]
  joint := total_joint A

theorem in_position (a b : ℝ) (x : Kin E) :
    ArealFourier.fourier ((history A).U a b x) =
      shift ((3:ℝ)/4*(b-a)) (ArealFourier.fourier ((dynamics A).U a b x)) :=
  (VolumeShift.shift_fourier _ _).symm

#print axioms total
#print axioms total_ae
#print axioms total_joint
#print axioms history
#print axioms in_position

end ADM.Gowdy.VolumeFlow
