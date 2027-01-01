import SlicePairBase

/-! # Seven lapse operators on a common coordinate-stable space of sections -/
noncomputable section
namespace ADM.Slice.Pair
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : X → ℝ} {x y p q : X} {h t s : ℝ}

/-- A local representation at the graph F, for the selected ordered pair of
labels. The surrounding section chart can contain general embeddings, even
though the central embedding is a time graph. The same seven endomorphisms
and the same normal field are used for all sixteen coordinate pairs.
Closure is only tested at the center on mixed products times constants. -/
structure Tests (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : ℝ) (F : X → ℝ) (x y : X) where
  Ω : Type
  χ : Ω → Surface
  o : Ω
  base : χ o = slopeGraph F
  n : Ω → X → TiltIndex → Op E
  D : Submodule ℂ (Ω → E)
  const : ∀ v : E, (fun _ : Ω => v) ∈ D
  left : ∀ i, Symbol.Stable D (Symbol.coord χ o x (component i))
  right : ∀ j, Symbol.Stable D (Symbol.coord χ o y (component j))
  H : Module.End ℂ D
  K : Symbol.Channel → Module.End ℂ D
  R : Symbol.Channel → Module.End ℂ D
  one : ∀ i j, Symbol.Rule H (left i) (right j) h 1 x y
    (fun u => (n u x i).toLinearMap) (fun u => (n u y j).toLinearMap)
  pulse : ∀ k i j, Symbol.Rule (K k) (left i) (right j) h (Symbol.pulse k) x y
    (fun u => (n u x i).toLinearMap) (fun u => (n u y j).toLinearMap)
  first : ∀ k i j, Symbol.FirstOrder (R k) (Symbol.mult (left i)) (Symbol.mult (right j))
  close : ∀ k i j v,
    (Symbol.br H (K k) (Symbol.testSection (left i) (right j) v (const v))).val o =
    (R k (Symbol.testSection (left i) (right j) v (const v))).val o

variable {G : Field E}

namespace Tests

/-- The normal at the center contracts against the graph conormal, and its
square reads the same inverse metric at that event across all choices of graph. -/
def UnitAt (r : Tests E h F x y) (G : Field E) (z : X) : Prop :=
  TiltUnit (G (r.χ r.o z).1 (r.χ r.o z).2)
    (slope (fun w => (r.χ r.o w).1) z) (r.n r.o z)

/-- Evaluation of the scalar unit relation on a prescribed jet. -/
theorem UnitAt.at_slope {r : Tests E h F x y} {z : X}
    (hu : r.UnitAt G z) (ht : F z = t) (hp : ∀ v, fderiv ℝ F z v = dotProduct p v) :
    TiltUnit (G t z) p (r.n r.o z) := by
  unfold UnitAt at hu
  rw [r.base] at hu
  change TiltUnit (G (F z) z) (slope F z) (r.n r.o z) at hu
  rwa [ht, slope_eq hp] at hu

/-- Equation (3) forces all sixteen cross-commutations. -/
theorem commute (r : Tests E h F x y) (hh : h ≠ 0) (hxy : SlopeSeparated x y)
    (i j : TiltIndex) : Commute (r.n r.o x i) (r.n r.o y j) := by
  have he := Symbol.section_seven hh (separated hxy) (r.one i j) (fun k => r.pulse k i j)
    r.const (fun k => r.first k i j) (fun k => r.close k i j)
  show _ * _ = _ * _
  ext v
  exact DFunLike.congr_fun he v

end Tests
#print axioms Tests.UnitAt.at_slope
#print axioms Tests.commute
end ADM.Slice.Pair
