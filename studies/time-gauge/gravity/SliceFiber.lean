import SliceFiberRead

/-! # Shifted classical histories as exact components of diagonal spacetime operators -/
noncomputable section
namespace ADM.Slice.Fiber

open Pair Shift
open scoped BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

variable {G g A : Coeff} {frame : Frame} {t : ℝ}

theorem entry_view_iff (hA : Bounds A) (t : ℝ) (i j : TiltIndex)
    (f : ℝ → ℝ) (hf : Continuous f) (hb : ∃ C : ℝ, ∀ η, |f η| ≤ C) :
    entry A hA t i j = view t f hf hb ↔ ∀ η, A t η i j = f (η+t) := by
  rw [entry_multiplier, view_multiplier, multiplier_injective.eq_iff]
  constructor
  · intro h η
    exact Complex.ofReal_injective (congrArg (fun a : ℝ →ᵇ ℂ => a η) h)
  · exact fun h => BoundedContinuousFunction.ext fun η => congrArg Complex.ofReal (h η)

theorem fits_view_metric (hG : Bounds G) (hg : Bounds g) (hD : DualAt G g t)
    (ht : ∀ z ∈ slopeBox, jet (fun w : X => (t,w)) z ∈ frame.dom) (i j : TiltIndex)
    (f : ℝ → ℝ) (hf : Continuous f) (hb : ∃ C : ℝ, ∀ η, |f η| ≤ C)
    (hx : ∀ η, g t η i j = f (η+t)) :
    Fits (inverse G hG) (metric g hg) t (view t f hf hb) := by
  rw [← (entry_view_iff hg t i j f hf hb).mpr hx]
  exact fits_metric hG hg hD ht i j

theorem fits_view_inverse (hG : Bounds G) (hg : Bounds g) (hD : DualAt G g t)
    (ht : ∀ z ∈ slopeBox, jet (fun w : X => (t,w)) z ∈ frame.dom) (i j : TiltIndex)
    (f : ℝ → ℝ) (hf : Continuous f) (hb : ∃ C : ℝ, ∀ η, |f η| ≤ C)
    (hx : ∀ η, G t η i j = f (η+t)) :
    Fits (inverse G hG) (metric g hg) t (view t f hf hb) := by
  rw [← (entry_view_iff hG t i j f hf hb).mpr hx]
  exact fits_inverse hG hg hD ht i j

/-- A single trajectory for all entries, with η the translation variable. -/
abbrev History := ℝ → TiltIndex → TiltIndex → ℝ

def slide (a : History) : Coeff := fun t η => a (η+t)

theorem bounds_slide {a : History} (hc : ∀ i j, Continuous (fun r => a r i j))
    (hb : ∀ i j, ∃ C : ℝ, ∀ r, |a r i j| ≤ C) : Bounds (slide a) where
  cont _ i j := (hc i j).comp (continuous_id.add continuous_const)
  bound t i j := ⟨(hb i j).choose, fun η => (hb i j).choose_spec (η+t)⟩

theorem dual_slide {A a : History} (t : ℝ)
    (hs : ∀ r i j, A r i j = A r j i)
    (hl : ∀ r i j, (∑ k, A r i k * a r k j) = if i = j then 1 else 0)
    (hr : ∀ r i j, (∑ k, a r i k * A r k j) = if i = j then 1 else 0) :
    DualAt (slide A) (slide a) t :=
  ⟨fun η => hs (η+t), fun η => hl (η+t), fun η => hr (η+t)⟩

/-- All coefficients of a shifted trajectory transform by the same conjugation. -/
theorem entry_slide {a : History} (ha : Bounds (slide a)) (t : ℝ) (i j : TiltIndex) :
    entry (slide a) ha t i j = unitary (-t) * entry (slide a) ha 0 i j * unitary t := by
  change _ = view t (fun η => slide a 0 η i j) (ha.cont 0 i j) (ha.bound 0 i j)
  exact (entry_view_iff ha _ _ _ _ _ _).mpr (by simp [slide])

#print axioms entry_view_iff
#print axioms fits_view_metric
#print axioms fits_view_inverse
#print axioms entry_slide

end ADM.Slice.Fiber
