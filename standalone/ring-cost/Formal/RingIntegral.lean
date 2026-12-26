import Formal.RingGap
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Finite-horizon histories with arbitrary probability kernels on a
measurable vertex space. The child relation may discard a null set at
each history. Selection never presumes an atom of positive probability.
-/
noncomputable section
namespace RingIntegral
open RingGap MeasureTheory

universe u
variable {V : Type u} [MeasurableSpace V]

structure Branches (V : Type u) [MeasurableSpace V] where
  next : V → V → Prop
  height : V → ℕ
  shorter : ∀ i j, next i j → height j < height i
  law : V → Measure V
  total : ∀ i, (∃ j, next i j) → IsProbabilityMeasure (law i)
  full : ∀ i, (∃ j, next i j) → ∀ᵐ j ∂law i, next i j

/-- Scalar conditional averages are sufficient for both the measurement
data and the future score loss. No common reference distribution on
the outcomes of different histories is assumed. -/
def Mean (D : Branches V) (f : V → ℝ) :=
  ∀ i, (∃ j, D.next i j) → Integrable f (D.law i) ∧ ∫ j, f j ∂D.law i = f i

variable {D : Branches V} {f g : V → ℝ}

theorem Mean.select (hf : Mean D f) {i : V} (hi : ∃ j, D.next i j) {a : ℝ} (high : a < f i) :
    ∃ j, D.next i j ∧ a < f j := by
  haveI := D.total i hi
  obtain ⟨integrable,eq⟩ := hf i hi
  by_contra! all
  have le := integral_mono_ae integrable (integrable_const a) ((D.full i hi).mono all)
  rw [eq,integral_const,measureReal_univ_eq_one,one_smul] at le
  exact high.not_ge le

def history (D : Branches V) : History V where
  next := D.next
  height := D.height
  shorter := D.shorter
  Fair := Mean D
  constant c i hi := by
    haveI := D.total i hi
    exact ⟨integrable_const c, by rw [integral_const,measureReal_univ_eq_one,one_smul]⟩
  sub hf hg i hi := by
    obtain ⟨a,b⟩ := hf i hi
    obtain ⟨c,d⟩ := hg i hi
    exact ⟨a.sub c, by rw [integral_sub a c,b,d]⟩
  mul t _ hf i hi := by
    obtain ⟨a,b⟩ := hf i hi
    exact ⟨a.const_mul _, by rw [integral_const_mul,b]⟩
  select hf _ hi _ high := Mean.select hf hi high

end RingIntegral
