import ModularTime.OneSided

noncomputable section
namespace ModularTime.Words
variable {A : Type*} [Ring A] {S : Set A} {a b : A} {m n i j : ℕ}

open Set MeasureTheory Filter
open scoped ComplexConjugate
variable {f g : ℝ → ℂ}

def realPart (f : ℝ → ℂ) (t : ℝ) := f t + conj (f (-t))
def imagPart (f : ℝ → ℂ) (t : ℝ) := (f t - conj (f (-t))) * Complex.I

/-- Fourier transform of a finite complex measure carried on (0,∞). -/
def High (f : ℝ → ℂ) := Above (realPart f) ∧ Above (imagPart f)

theorem High.neg (h : High f) : High (-f) := by
  have a : realPart (-f) = -realPart f := by
    funext t
    simp only [realPart,Pi.neg_apply,map_neg]
    ring
  have b : imagPart (-f) = -imagPart f := by
    funext t
    simp only [imagPart,Pi.neg_apply,map_neg]
    ring
  rw [High,a,b]
  exact ⟨h.1.neg,h.2.neg⟩

theorem High.sub (h : High f) (k : High g) : High (f-g) := by
  have a : realPart (f-g) = realPart f-realPart g := by
    funext t
    simp only [realPart,Pi.sub_apply,map_sub]
    ring
  have b : imagPart (f-g) = imagPart f-imagPart g := by
    funext t
    simp only [imagPart,Pi.sub_apply,map_sub]
    ring
  rw [High,a,b]
  exact ⟨h.1.sub k.1,h.2.sub k.2⟩

theorem High.opposite (h : High f) (k : High g) (e : ∀ t, f t = g (-t)) :
    f 0 = 0 ∧ g 0 = 0 := by
  have a := h.1.opposite k.1 (fun t => by simp only [realPart,e])
  have b := h.2.opposite k.2 (fun t => by simp only [imagPart,e])
  simp only [realPart,imagPart,neg_zero] at a b
  have c := (mul_eq_zero.mp b).resolve_right Complex.I_ne_zero
  have z : f 0 = 0 := by
    rw [← sub_eq_zero.mp c,← two_mul] at a
    exact (mul_eq_zero.mp a).resolve_left two_ne_zero
  exact ⟨z, by simpa only [neg_zero,← z] using (e 0).symm⟩

theorem High.split (h : High f) (k : High g)
    (e : (∀ t, f t + g (-t) = 0) ∨ (∀ t, f t - g (-t) = 0)) :
    f 0 = 0 ∧ g 0 = 0 := by
  rcases e with a|a
  · simpa only [Pi.neg_apply,neg_eq_zero] using
      h.opposite k.neg (fun t => eq_neg_of_add_eq_zero_left (a t))
  · exact h.opposite k (fun t => sub_eq_zero.mp (a t))
end ModularTime.Words
