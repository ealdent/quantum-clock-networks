import Formal.ClockLampOrderPhysical

/-!
One chronological cut implements any binary labeling of the
retained rows. A prescribed margin on both sides of the cut
can coexist with an arbitrary earlier cutoff.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampCut
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampDecision FiniteDial Spectrum Storage Onset
variable {A Y : Type} [Fintype A] [Fintype Y] {a d z δ : ℝ}
variable {R : Rule levels a A} {D : Rule levels a (A ⊕ Y)}

def policy (early : Bool) (θ t : ℝ) := if t < θ then early else !early

def Clear (θ d t : ℝ) := t+d < θ ∨ θ+d < t

omit [Fintype Y] in
theorem split (x : A → ℝ) (c : A → Bool) (early : Bool) (z : ℝ) (d : ℝ)
    (p : ∀ i, x i + 2*d < z)
    (g : ∀ i j, c i = early → c j ≠ early → x i + 2*d < x j) :
    ∃ θ, θ+d < z ∧ ∀ i, if c i = early then x i + d < θ else θ+d < x i := by
  let S := insert z ((univ.filter fun j => c j ≠ early).image x)
  have h : S.Nonempty := ⟨z,mem_insert_self ..⟩
  let t := S.min' h
  have b : t ≤ z := min'_le _ _ (mem_insert_self ..)
  let V := insert (t-1) ((univ.filter fun j => c j = early).image (fun j => x j+2*d))
  have r : V.Nonempty := ⟨_,mem_insert_self ..⟩
  let s := V.max' r
  have u : s < t := by
    have m : s ∈ V := max'_mem _ r
    rcases mem_insert.mp m with q|q
    · linarith
    obtain ⟨i,k,y⟩ := mem_image.mp q
    have l : t ∈ S := min'_mem _ h
    rcases mem_insert.mp l with w|w
    · linarith [p i]
    obtain ⟨j,n,f⟩ := mem_image.mp w
    linarith [g i j (mem_filter.mp k).2 (mem_filter.mp n).2]
  refine ⟨(s+t)/2-d,by linarith,fun i => ?_⟩
  split_ifs with e
  · have w : x i + 2*d ≤ s :=
      le_max' V (x i+2*d) (mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩))
    linarith
  have w : t ≤ x i :=
    min'_le S (x i) (mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩))
  linarith

end ClockNetwork.LampCut
