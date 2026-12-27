import Formal.ClockLampFrameSplit

/-!
Add a coordinate to one phase group. Randomize the old
members together. Correlations already zero within that group
stay zero and the incoming coordinate is orthogonal to them.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable {A B I J : Type} [Fintype A] [Fintype B]
variable (g : I → J) (i : I) (p : Pattern A I) {a b : Bool → ℂ}
variable (ha : ∀ k, Complex.normSq (a k) = 1) (hb : ∀ k, Complex.normSq (b k) = 1)

def turn (g : I → J) (i : I) (b : Bool → ℂ) (k : Bool) (j : J) : ℂ :=
  if j = g i then b k else 1

def insertPhase (ha : ∀ k, Complex.normSq (a k) = 1) (hb : ∀ k, Complex.normSq (b k) = 1) :
    Pattern (A × Bool) I where
  toDraw := p.toDraw.prod fair
  z k j := if j=i then a k.2 else p.z k.1 j * turn g i b k.2 (g j)
  unit k j := by
    split
    · exact ha _
    rw [Complex.normSq_mul,p.unit,one_mul,turn]
    split
    · exact hb _
    exact map_one _

theorem incoming (j : I) (e : j ≠ i) (f : g j = g i) (z : fair.avg (fun t => a t * conj (b t)) = 0) :
    (insertPhase g i p ha hb).corr i j = 0 := by
  have h := p.toDraw.independent fair (fun y => conj (p.z y j)) (fun t => a t*conj (b t))
  rw [z,mul_zero] at h
  simp only [Pattern.corr,insertPhase,↓reduceIte,if_neg e,turn,if_pos f,map_mul]
  rw [← h]
  congr 1
  funext k
  ring

theorem preserve {j l : I} (e : j ≠ i) (f : l ≠ i) (h : p.corr j l = 0) :
    (insertPhase g i p ha hb).corr j l = 0 := by
  let d (t : Bool) := turn g i b t (g j) * conj (turn g i b t (g l))
  have u := p.toDraw.independent fair (fun y => p.z y j * conj (p.z y l)) d
  rw [← Pattern.corr,h,zero_mul] at u
  simp only [Pattern.corr,insertPhase,if_neg e,if_neg f,map_mul]
  rw [← u]
  congr 1
  funext k
  dsimp [d]
  ring

end ClockNetwork.LampFrame
