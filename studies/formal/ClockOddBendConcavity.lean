import Formal.ClockOddBendUniform

/-!
Strict concavity of a signed triangle as a function of the middle date, simultaneously for all splits of each sufficiently small total span.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddBend
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open scoped ComplexConjugate Matrix
open Filter Topology
open UnitaryClock (Model)
open OddLag (First center)
variable {X : Type} [Fintype X] {U : Mat X} {C : Model U} {x : X → ℂ}
variable {p q f g : X → ℝ} {n k j m : ℕ} {s t a b c u v : ℝ}
variable {A B : ℝ × ℝ → ℂ} {R L : ℝ → ℝ} {z : ℂ}

theorem positive (w : u ∈ Set.Icc (0:ℝ) 1) (n : ℕ) : 0 < u^n + (1-u)^n := by
  rcases w.1.eq_or_lt with h|h
  · rw [← h,sub_zero,one_pow]
    positivity
  exact add_pos_of_pos_of_nonneg (pow_pos h _) (pow_nonneg (sub_nonneg.mpr w.2) _)

theorem negative (h : First p f (k+1)) (w : ∑ i, p i = 1) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Set.Icc (0:ℝ) s,
      coefficient p f k * (curve p f s u).im < 0 := by
  obtain ⟨_,q,d,y,r⟩ := curvature h w
  have a : ∀ᶠ s in 𝓝 (0:ℝ), ∀ u ∈ Set.Icc (0:ℝ) 1, coefficient p f k * q (s,u) < 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u m
    have b : coefficient p f k * q (0,u) < 0 := by
      rw [y,← mul_assoc,mul_neg,← sq,neg_mul]
      exact neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero (live h)) (positive m _))
    exact (continuousAt_const.mul (d u)).eventually (gt_mem_nhds b)
  filter_upwards [a.filter_mono (nhdsWithin_le_nhds),self_mem_nhdsWithin] with s b m
  intro u j
  have s0 : 0 < s := m
  have z := b (u/s) ⟨div_nonneg j.1 s0.le,(div_le_one s0).mpr j.2⟩
  have g := r (s,u/s)
  simp only [div_mul_cancel₀ _ s0.ne'] at g
  rw [g,← mul_assoc]
  exact mul_neg_of_neg_of_pos z (pow_pos s0 _)

theorem concave (h : First p f (k+1)) (w : ∑ i, p i = 1) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), StrictConcaveOn ℝ (Set.Icc (0:ℝ) s)
      (graph p f (coefficient p f k) s) := by
  filter_upwards [negative h w] with s b
  apply strictConcaveOn_of_deriv2_neg' (convex_Icc _ _)
  · exact (continuous_iff_continuousAt.mpr fun t =>
      ((imaginary (start p f s t)).const_mul _).continuousAt).continuousOn
  intro u j
  rw [twice]
  exact b u j

end ClockNetwork.OddBend
