import Formal.ClockOddLagPairs

/-!
A symmetric weighted spectrum is unchanged by reflection against any test function. In particular all odd moments vanish, so the finite test is an equivalence.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLag
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}

variable {M : Type} [AddCommGroup M] [Module ℝ M]

theorem collect (p f : X → ℝ) (g : ℝ → M) (h : ∀ i ∈ univ, f i ∈ s) :
    ∑ i, p i • g (f i) = ∑ a ∈ s, mass p f a • g a := by
  rw [← Finset.sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro a _
  rw [mass,sum_smul]
  exact sum_congr rfl fun _ e => by rw [(mem_filter.mp e).2]

theorem reflected (h : Symmetric p f) (g : ℝ → M) :
    ∑ i, p i • g (f i) = ∑ i, p i • g (-f i) := by
  let s := univ.image f ∪ univ.image (-f)
  have b (i : X) (_ : i ∈ univ) : f i ∈ s := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have c (i : X) (_ : i ∈ univ) : (-f) i ∈ s :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  rw [collect p f g b]
  refine Eq.trans ?_ (collect p (-f) g c).symm
  apply sum_congr rfl
  intro a _
  rw [h a]
  simp [mass,neg_eq_iff_eq_neg]

theorem odd_zero (h : Symmetric p f) (k : ℕ) : moment p f (2*k+1) = 0 := by
  have r := reflected h (fun y => y^(2*k+1))
  simp only [smul_eq_mul,pow_succ _ (2*k),pow_mul,neg_sq,mul_neg,sum_neg_distrib] at r
  simp only [moment,pow_succ _ (2*k),pow_mul]
  linarith

theorem test :
    Symmetric p f ↔ ∀ k < (radii p f).card, moment p f (2*k+1) = 0 :=
  ⟨fun h k _ => odd_zero h k,symmetric⟩

end ClockNetwork.OddLag
