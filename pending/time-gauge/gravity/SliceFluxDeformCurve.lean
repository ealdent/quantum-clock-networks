import SliceFluxDeformVelocity
import SliceFluxDeformTransport

/-! # Differentiation of moving data and the radiative kernel -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum
open Quantum.LatticeTT (Lattice freq)
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}


/-- All periodic R-linear tests have a first variation in the joint
space-time topology. This includes affine tangents on the common domain. -/
def Velocity (F : ℝ → Data) (G : Data) : Prop :=
  ∀ L : Data →ₗ[R] R, Variation (fun s => L (F s)) (L G)

theorem line_velocity (F G : Data) :
    Velocity (fun s : ℝ => F+s • G) G := by
  intro L
  have he (s : ℝ) : L (s • G) = s • L G := (L.restrictScalars ℝ).map_smul s G
  simp only [map_add,he]
  exact Variation.line _ _

theorem parallel_velocity (h : Spacelike T) (M N : R) (F : Data) :
    Velocity (fun s : ℝ => rate (T+s • M) N (F+s • rate T M F))
      ((N*M) • evolve h (evolve h F)) :=
  parallel_variation h M N F

variable {F : ℝ → Data} {G : Data}

/-- Product rule at zero input, allowing both the test and surface to move. -/
theorem Velocity.zero_density (hv : Velocity F G) (hz : F 0 = 0)
    (T N : R) (m : Label) (r : ℝ) :
    Variation (fun s : ℝ => density (T+s • N) (F s) (datum (T+s • N) m r))
      (density T G (datum T m r)) := by
  let D := times (plane m.val.1 m.val.2) 1
  have hT := hv ((left D).comp (gate T))
  have hN := hv ((left D).comp (pencil (normal N)))
  have ht : Variation (fun s : ℝ => s • (1:R)) 1 := by
    simpa only [zero_add] using Variation.line 0 1
  have hp := (C_variation T N (freq m.val.1) m.val.1 r).mul (hT.sub (ht.mul hN))
  simp only [hz,map_zero,zero_smul,zero_mul,mul_zero,zero_add,sub_zero,add_zero,
    LinearMap.comp_apply] at hp
  have hd (s : ℝ) : dot (gate (T+s • N) (F s)) D =
      left D (gate T (F s)) - (s • (1:R)) * left D (pencil (normal N) (F s)) := by
    rw [dot_line,smul_neg,← sub_eq_add_neg,smul_mul_assoc,one_mul]
    rfl
  simp only [density_gate,datum,dot_times _ _ (C _ _ _ _)]
  change Variation (fun s : ℝ => C (T+s • N) (freq m.val.1) m.val.1 r *
    dot (gate (T+s • N) (F s)) D) _
  simp_rw [hd]
  exact hp

theorem Velocity.coefficient (hv : Velocity F G) (h : Spacelike T) (N : R) (i : Index) :
    HasDerivAt (fun s : ℝ => coefficient (T+s • N) i (F s))
      (coefficient T i (G - rate T N (F 0))) 0 := by
  have hh : Velocity (fun s => F s - F 0) G := by
    intro L
    simpa only [map_sub,sub_zero] using (hv L).sub (Variation.const (L (F 0)))
  have hz := (hh.zero_density (sub_self _) T N i.1 (offset i.2)).average.const_mul ((2:ℝ)⁻¹)
  have hd₁ : HasDerivAt (fun s : ℝ => GraphFlux.coefficient (T+s • N) i (F s - F 0))
      (GraphFlux.coefficient T i G) 0 := hz
  have hd := hd₁.fun_add (coefficient_velocity h N i (F 0))
  rw [rate_eq h,map_sub,sub_eq_add_neg]
  simpa only [map_sub,sub_add_cancel] using hd

/-- A horizontal first jet leaves every radiative coefficient stationary. -/
theorem parallel_read (h : Spacelike T) (N : R) (i : Index) (F : Data) :
    HasDerivAt (fun s : ℝ => coefficient (T+s • N) i (F+s • rate T N F)) 0 0 := by
  simpa only [zero_smul,add_zero,sub_self,map_zero] using
    (line_velocity F (rate T N F)).coefficient h N i

#print axioms parallel_velocity
#print axioms Velocity.coefficient
#print axioms parallel_read
end ADM.Slice.GraphFlux
