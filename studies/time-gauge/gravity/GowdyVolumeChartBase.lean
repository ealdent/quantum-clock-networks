import GowdyVolumeCurrentRate
import GowdyVolumeTraceNorm

/-! # Local flux variables in volume time

The launch area is a, the running log area b and the volume coordinate c.
The second component may take values in a different Hilbert space. -/

noncomputable section
namespace ADM.Gowdy.VolumeChart
open Filter History MeasureTheory Set VolumeProp VolumeTrace VolumeFlow VolumeCurrent
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def α : ℝ := 3/4

theorem α_pos : 0 < α := by norm_num [α]

/-- A norm-continuous factor of the positive term in the generator. -/
structure Factor (A : Model E) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] where
  B : ℝ → E →L[ℂ] F
  cont : Continuous B
  square : ∀ b, (ContinuousLinearMap.adjoint (B b)).comp (B b) = A.C b

def f (A : Model E) (R a : ℝ) (x : Kin E) (b c : ℝ) : E :=
  (Real.sqrt α : ℂ) • T R c ((history A).U a b x)

variable {A : Model E}

def g (G : Factor A F) (R a : ℝ) (z : Kin E) (b c : ℝ) : F :=
  G.B b (T R c ((history A).U a b z))

theorem Factor.square_apply (G : Factor A F) (b : ℝ) (v : E) :
    ContinuousLinearMap.adjoint (G.B b) (G.B b v) = A.C b v :=
  congrArg (fun C : E →L[ℂ] E => C v) (G.square b)

theorem norm_current (G : Factor A F) (R a : ℝ) (x z : Kin E) (b c : ℝ) :
    ‖f A R a x b c‖^2 + ‖g G R a z b c‖^2 =
      current (A.C b) R c ((history A).U a b x) ((history A).U a b z) := by
  rw [f,g,norm_smul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt α_pos.le,current,← G.square_apply,
    ContinuousLinearMap.adjoint_inner_right]
  have h : (⟪g G R a z b c,g G R a z b c⟫_ℂ).re = ‖g G R a z b c‖^2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [g] at h
  rw [h,α]

#print axioms α
#print axioms α_pos
#print axioms Factor
#print axioms Factor.B
#print axioms Factor.cont
#print axioms Factor.square
#print axioms f
#print axioms g
#print axioms Factor.square_apply
#print axioms norm_current

end ADM.Gowdy.VolumeChart
