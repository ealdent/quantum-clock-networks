import Formal.ClockCompressedPacket

/-!
Disjoint supports make expansion an isometry on all amplitudes.
A common energy per fiber suffices for conservation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Compressed
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Monitor Grouped
variable (tag : Y → I) (v : Y → ℂ)
variable (b : Function.Surjective tag) (p : ∀ y, v y ≠ 0)
include b p in
theorem isometry (u : I → ℂ) :
    weight (expand tag v u) = weight u := by
  rw [weight,← sum_fiberwise _ tag,weight]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← mul_one (Complex.normSq (u i)),← one tag v b p i,mass,mul_sum]
  apply sum_congr rfl
  intro y h
  change Complex.normSq (u (tag y) * part tag v y) = _
  rw [map_mul,(mem_filter.mp h).2]

omit [Fintype I] in
theorem transfer (E : I → ℝ) (L : Y → ℝ) (h : ∀ y, E (tag y) = L y) (u : I → ℂ) :
    expand tag v (paint E u) = paint L (expand tag v u) := by
  funext y
  change paint E u (tag y) * part tag v y = (L y:ℂ) * (u (tag y) * part tag v y)
  rw [paint_at,h,mul_assoc]

structure Copy (q : Reference I) (r : Reference Y) where
  map : Offset.Map I Y
  iso : ∀ u, weight (map u) = weight u
  intertwine : ∀ u, map (q.law u) = r.law (map u)
  state : map q.state = r.state

def reduce (E : I → ℝ) (h : weight v = 1) : Reference I where
  law := paint E
  herm := paint_sym _
  state := wave tag v
  normalized := (normal tag v).trans h

def representation (E : I → ℝ) (r : Reference Y) (p : ∀ y, r.state y ≠ 0)
    (e : r.law = paint (E ∘ tag)) (f : Function.Surjective tag) :
    Copy (reduce tag r.state E r.normalized) r where
  map := expand tag r.state
  iso := isometry _ _ f p
  intertwine u := by
    rw [e]
    exact transfer tag r.state E _ (fun _ => rfl) u
  state := recover _ _ f p

end ClockNetwork.Compressed
