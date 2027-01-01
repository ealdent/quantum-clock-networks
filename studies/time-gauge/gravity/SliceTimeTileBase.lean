import Mathlib.Analysis.InnerProductSpace.Adjoint
import SlicePairBase
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # A two-variable Hilbert space for the commutator of a moving observable -/
noncomputable section
namespace ADM.Slice.TimeTile
open Filter Set MeasureTheory Pair
open scoped Topology Real InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1300000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G V : ℝ → Op E} {a R r t : ℝ}

/-- Left half of the interval records the starting value, right half the increments. -/
abbrev μ : Measure ℝ := volume.restrict (Ioc (-1 : ℝ) 1)
abbrev square : Measure (ℝ × ℝ) := μ.prod μ
abbrev Tile (E : Type) [NormedAddCommGroup E] := Lp E 2 square

structure Regular (G V : ℝ → Op E) : Prop where
  deriv : ∀ t, HasDerivAt G (V t) t
  continuous : Continuous V
  self : ∀ t, IsSelfAdjoint (G t)

def edge (a R t : ℝ) := (t-a)/(4*R)

def row (G V : ℝ → Op E) (a R u : ℝ) : Op E :=
  if u ≤ 0 then G a else (4*R) • V (a+4*R*u)

def cut (G V : ℝ → Op E) (a R t u : ℝ) : Op E :=
  if u ≤ edge a R t then row G V a R u else 0

def kernel (G V : ℝ → Op E) (a R : ℝ) (z : ℝ × ℝ) : Op E :=
  row G V a R z.1 * row G V a R z.2 - row G V a R z.2 * row G V a R z.1

def leftField (_G _V : ℝ → Op E) (a R t : ℝ) (z : ℝ × ℝ) : Op E :=
  if z.1 ≤ edge a R t then Real.sqrt R • (1 : Op E) else 0

def rightField (G V : ℝ → Op E) (a R t : ℝ) (z : ℝ × ℝ) : Op E :=
  if z.2 ≤ edge a R t then (2*Real.sqrt R)⁻¹ • kernel G V a R z else 0

def Represents (f : ℝ × ℝ → Op E) (L : E →L[ℂ] Tile E) : Prop :=
  ∀ v, ⇑(L v) =ᵐ[square] fun z => f z v

open Classical in
/-- Totalization outside the regular class. The representing map, whenever
it exists, is unique by almost-everywhere equality. -/
def realize (f : ℝ × ℝ → Op E) : E →L[ℂ] Tile E :=
  if h : ∃ L, Represents f L then h.choose else 0

def left (G V : ℝ → Op E) (a R t : ℝ) : E →L[ℂ] Tile E :=
  realize (leftField G V a R t)

def right (G V : ℝ → Op E) (a R t : ℝ) : E →L[ℂ] Tile E :=
  realize (rightField G V a R t)

omit [CompleteSpace E] in
theorem Represents.unique {f : ℝ × ℝ → Op E} {L M : E →L[ℂ] Tile E}
    (hL : Represents f L) (hM : Represents f M) : L = M :=
  ContinuousLinearMap.ext fun v => Lp.ext ((hL v).trans (hM v).symm)

theorem edge_mem (hR : 0 < R) (ht : t ∈ Icc a (a + 4*R)) :
    edge a R t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hl,hu⟩ := ht
  exact ⟨div_nonneg (sub_nonneg.mpr hl) (by positivity),
    (div_le_iff₀ (by positivity : 0 < 4*R)).mpr (by linarith)⟩

#print axioms Represents.unique
#print axioms edge_mem
end ADM.Slice.TimeTile
