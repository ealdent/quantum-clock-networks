import Formal.ClockOnsetQuadratic

/-!
Products of finite responses are again finite, so denominators
can be cleared while keeping a bound on frequency support.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

variable {Λ Δ : Finset ℝ} {f g : ℝ → ℂ}

def plusSet (Λ Δ : Finset ℝ) := (Λ ×ˢ Δ).image fun z => z.1 + z.2

theorem size (Λ Δ : Finset ℝ) : (plusSet Λ Δ).card ≤ Λ.card * Δ.card :=
  card_image_le.trans_eq (card_product ..)

theorem Modes.times (a : Modes Λ f) (b : Modes Δ g) :
    Modes (plusSet Λ Δ) (fun t => f t * g t) := by
  obtain ⟨v,p⟩ := a
  obtain ⟨w,q⟩ := b
  let r (i j : ℝ) (t : ℝ) := v i * w j * rotation (i+j) t
  have h : (fun t => f t * g t) = (fun t => ∑ i ∈ Λ, ∑ j ∈ Δ, r i j t) := by
    funext t
    rw [p,q,signal,signal,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [r,id,Density.add]
    ring
  rw [h]
  apply Modes.total Λ (fun i t => ∑ j ∈ Δ, r i j t)
  intro i u
  apply Modes.total Δ (r i)
  intro j d
  exact Modes.single _ (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨u,d⟩,rfl⟩)

def Limited (Λ : Finset ℝ) (f : ℝ → ℝ) := Modes Λ (fun t => (f t:ℂ))

variable {p q : ℝ → ℝ}

theorem Limited.sub (a : Limited Λ p) (b : Limited Λ q) :
    Limited Λ (fun t => p t - q t) := by
  simpa only [Limited,Complex.ofReal_sub] using (Modes.minus a b)

theorem Limited.mul (a : Limited Λ p) (b : Limited Δ q) :
    Limited (plusSet Λ Δ) (fun t => p t * q t) := by
  simpa only [Limited,Complex.ofReal_mul] using (Modes.times a b)

theorem Limited.le (a : Limited Λ p) (j : Λ ⊆ Δ) : Limited Δ p := Modes.more a j

end ClockNetwork.Onset
