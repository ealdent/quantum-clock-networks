import SliceGraphBase

/-! # A strongly continuous unitary group on a complex Hilbert space -/
noncomputable section
namespace ADM.Slice
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure GroupLaw (U : ℝ → Pair.Op E) : Prop where
  joint : Continuous (fun p : ℝ × E => U p.1 p.2)
  zero : U 0 = 1
  add : ∀ t s, U (t+s) = U t * U s
  inner : ∀ t x y, ⟪U t x,U t y⟫_ℂ = ⟪x,y⟫_ℂ

#print axioms GroupLaw.inner

end ADM.Slice
