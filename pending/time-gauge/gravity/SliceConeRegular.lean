import SliceConeRoots

/-! # Desingularized operator coefficients at a characteristic speed -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Cone
open Pair
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {r a b : ι → ℝ} {S T : Finset ι} {i j : ι}
  {s t M A B : ℝ}

def speedU (r a b : ι → ℝ) (M s : ℝ) (i : ι) :=
  r i * left M (a i) s * core M (a i) (b i) s

def speedV (r a b : ι → ℝ) (M s : ℝ) (i : ι) :=
  r i * (a i - b i)^2 * right M (a i) s ^ 3 / core M (a i) (b i) s ^ 3

def speedW (r a b : ι → ℝ) (M s : ℝ) (i : ι) :=
  (r i)^2 * (a i - b i)^2 * s * right M (a i) s ^ 2 / core M (a i) (b i) s ^ 2

def reading (r a b : ι → ℝ) (M : ℝ) (i : ι) :=
  if a i = M then r i * core M (a i) (b i) 0 else 0

theorem reading_ne (ha : a i = M) (hb : b i < a i) (hr : r i ≠ 0) :
    reading r a b M i ≠ 0 := by
  rw [reading,if_pos ha]
  exact mul_ne_zero hr (core_pos ha.le hb (left_mem_Icc.mpr zero_le_one)).ne'

theorem reading_eq_zero (ha : a i ≠ M) : reading r a b M i = 0 :=
  if_neg ha
#print axioms reading_ne
#print axioms reading_eq_zero

end Cone

end ADM.Slice
