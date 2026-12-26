import ClockFlow.GroundReadout

/-! A uniform state of a given rank and the probability of a
register slice. The constraint is the orthogonal complement. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] {G : Obs J}

def uniform (I : Type*) [Fintype I] (G : Obs J) : Obs J :=
  (Fintype.card I : ℝ)⁻¹ • G

def density (W : Obs J) := W.PosSemidef ∧ trace W = 1

theorem positive (g : legal G) : G.PosSemidef := by
  simpa only [g.1.eq,g.2] using posSemidef_conjTranspose_mul_self G

theorem uniform_state [Nonempty I] (g : legal G) (r : trace G = size I) :
    density (uniform I G) := by
  refine ⟨(positive g).smul (by positivity : 0 ≤ (Fintype.card I : ℝ)⁻¹),?_⟩
  rw [uniform,trace_smul,Complex.real_smul,r,size,Complex.ofReal_inv,Complex.ofReal_natCast,
    inv_mul_cancel₀ (by positivity)]

omit [Fintype J] in
theorem undo_scale [Nonempty I] (G : Obs J) :
    (Fintype.card I : ℝ) • uniform I G = G := smul_inv_smul₀ (by positivity) G

theorem slice_chance (G : Obs J) (Z : Matrix J I ℂ) :
    trace (side Z * uniform I G) = (Fintype.card I : ℝ)⁻¹ • mass G Z := by
  rw [uniform,Matrix.mul_smul,trace_smul,side,Matrix.mul_assoc,trace_mul_comm Z,mass]

variable [DecidableEq J]

theorem complement (g : legal G) : legal (1-G) := by
  refine ⟨by simp [IsHermitian,g.1.eq],?_⟩
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,g.2,sub_self,sub_zero]

theorem ground (I : Type*) [Fintype I] (g : legal G) :
    (1-G) * uniform I G = 0 ∧ uniform I G * (1-G) = 0 := by
  simp [uniform,Matrix.sub_mul,Matrix.mul_sub,g.2]

theorem fixed (I : Type*) [Fintype I] (g : legal G) :
    flipSide G * uniform I G = uniform I G := by
  rw [uniform,Matrix.mul_smul,still g]

end ClockFlow.GroundRelation
