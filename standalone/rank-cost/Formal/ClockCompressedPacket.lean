import Formal.ClockGroupedBrackets

/-!
Collapse each fiber to its normalized component of the original state.
A label must have positive mass for this isometry.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Compressed
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq I]

open scoped ComplexConjugate
variable (tag : Y → I) (v : Y → ℂ)
def mass (i : I) := ∑ y ∈ univ.filter (fun y => tag y = i), Complex.normSq (v y)
def wave (i : I) := (Real.sqrt (mass tag v i) : ℂ)

theorem positive (b : Function.Surjective tag) (p : ∀ y, v y ≠ 0) (i : I) :
    0 < mass tag v i := by
  obtain ⟨y,e⟩ := b i
  exact sum_pos (fun z _ => Complex.normSq_pos.mpr (p z))
    ⟨y,mem_filter.mpr ⟨mem_univ _,e⟩⟩

theorem square (i : I) : Complex.normSq (wave tag v i) = mass tag v i := by
  rw [wave,Complex.normSq_ofReal,← sq,Real.sq_sqrt]
  exact sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem normal [Fintype I] : weight (wave tag v) = weight v := by
  simp only [weight,square,mass,sum_fiberwise]

def part (y : Y) := v y / wave tag v (tag y)

theorem one (b : Function.Surjective tag) (p : ∀ y, v y ≠ 0) (i : I) :
    mass tag (part tag v) i = 1 := by
  have g := (positive tag v b p i).ne'
  conv_rhs => rw [← div_self g]
  rw [mass,mass,sum_div]
  apply sum_congr rfl
  intro y h
  rw [part,(mem_filter.mp h).2,Complex.normSq_div,square,mass]

def expand : Offset.Map I Y where
  toFun u y := u (tag y) * part tag v y
  map_add' _ _ := funext fun _ => add_mul ..
  map_smul' _ _ := funext fun _ => mul_assoc ..

theorem recover (b : Function.Surjective tag) (p : ∀ y, v y ≠ 0) :
    expand tag v (wave tag v) = v := by
  funext y
  have h : wave tag v (tag y) ≠ 0 :=
    Complex.normSq_pos.mp ((square tag v _).symm ▸ positive tag v b p (tag y))
  change wave tag v _ * (v y / wave tag v _) = v y
  exact mul_div_cancel₀ _ h

end ClockNetwork.Compressed
