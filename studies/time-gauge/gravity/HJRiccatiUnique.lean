import HJRiccatiPole
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination

/-! # Uniqueness away from the singular initial point

For any solution Y, the residuals Y u_d - z² A_d solve the same
scalar linear equation. The quotient of two residuals is a first
integral wherever its denominator does not vanish. Two consecutive
parameters have independent residuals off the origin.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open Filter Set
open scoped Topology Real
set_option maxHeartbeats 550000

def residual (Y : ℝ → ℂ) (d : ℂ) (z : ℝ) : ℂ := Y z * u d z - (z:ℂ)^2 * A d z

def ratio (Y : ℝ → ℂ) (d : ℂ) (z : ℝ) : ℂ := residual Y d z / residual Y (d+1) z

variable {Y : ℝ → ℂ} {d : ℂ} {z : ℝ}

theorem residual_det (Y : ℝ → ℂ) (d : ℂ) (z : ℝ) :
    residual Y d z * u (d+1) z - residual Y (d+1) z * u d z = (z:ℂ)^3 := by
  unfold residual u A B
  calc
    _ = (z:ℂ)^3 * ((Real.sin z:ℂ)^2 + (Real.cos z:ℂ)^2) := by ring
    _ = _ := by rw [← Complex.ofReal_pow (Real.sin z), ← Complex.ofReal_pow (Real.cos z), ← Complex.ofReal_add,
      Real.sin_sq_add_cos_sq, Complex.ofReal_one, mul_one]

theorem residual_zero (hz : z ≠ 0) (he : residual Y d z = 0) :
    residual Y (d+1) z ≠ 0 ∧ u d z ≠ 0 ∧ Y z = y d z := by
  have hd := residual_det Y d z
  rw [he, zero_mul, zero_sub] at hd
  have h : residual Y (d+1) z * u d z ≠ 0 := by
    intro h0
    rw [h0, neg_zero] at hd
    exact (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hz)) hd.symm
  exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h,
    (eq_div_iff (right_ne_zero_of_mul h)).mpr (sub_eq_zero.mp he)⟩

theorem residual_deriv (d : ℂ) (hz : z ≠ 0) (h : SolvesAt Y z) :
    HasDerivAt (residual Y d) (((3 - Y z) * residual Y d z) / (z:ℂ)) z := by
  have hn := Complex.ofReal_ne_zero.mpr hz
  convert (h.1.hasDerivAt.mul (du d z)).sub (((dz z).pow 2).mul (dA d z)) using 1
  rw [div_eq_iff hn, residual, u, Pi.pow_apply]
  linear_combination (A d z - z * B d z) * h.2

theorem ratio_deriv (hz : z ≠ 0) (h : SolvesAt Y z) (hn : residual Y (d+1) z ≠ 0) :
    HasDerivAt (ratio Y d) 0 z := by
  convert (residual_deriv d hz h).div (residual_deriv (d+1) hz h) hn using 1
  ring

theorem unique_interval {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    (hn : ∀ x ∈ s, x ≠ (0:ℝ)) (h : ∀ x ∈ s, SolvesAt Y x)
    (hz : z ∈ s) (he : residual Y d z = 0) :
    ∀ x ∈ s, u d x ≠ 0 ∧ Y x = y d x := by
  let good (a : ℂ) := s ∩ residual Y a ⁻¹' ({0}ᶜ : Set ℂ)
  have ho (a : ℂ) : IsOpen (good a) := by
    have c : ContinuousOn (residual Y a) s :=
      fun x hx => (residual_deriv a (hn x hx) (h x hx)).continuousAt.continuousWithinAt
    exact c.isOpen_inter_preimage hs isOpen_compl_singleton
  have dr (x : ℝ) (hx : x ∈ good (d+1)) : HasDerivAt (ratio Y d) 0 x :=
    ratio_deriv (hn x hx.1) (h x hx.1) hx.2
  have op : IsOpen (good (d+1) ∩ ratio Y d ⁻¹' ({0} : Set ℂ)) :=
    (ho _).isOpen_inter_preimage_of_deriv_eq_zero
      (fun x hx => (dr x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (dr x hx).deriv) _
  have eq : good (d+1) ∩ ratio Y d ⁻¹' ({0} : Set ℂ) =
      s ∩ residual Y d ⁻¹' {0} := by
    ext x
    change ((x ∈ s ∧ residual Y (d+1) x ≠ 0) ∧ residual Y d x / residual Y (d+1) x = 0) ↔
      (x ∈ s ∧ residual Y d x = 0)
    constructor
    · rintro ⟨⟨hx,hx'⟩,h0⟩
      exact ⟨hx, (div_eq_zero_iff.mp h0).resolve_right hx'⟩
    · rintro ⟨hx,h0⟩
      exact ⟨⟨hx,(residual_zero (hn x hx) h0).1⟩, by rw [h0, zero_div]⟩
  rw [eq] at op
  have cover : s ⊆ (s ∩ residual Y d ⁻¹' {0}) ∪ good d := by
    intro x hx
    by_cases e : residual Y d x = 0
    · exact Or.inl ⟨hx,e⟩
    · exact Or.inr ⟨hx,e⟩
  have disj : Disjoint (s ∩ residual Y d ⁻¹' {0}) (good d) :=
    disjoint_left.mpr fun _ ha hb => hb.2 ha.2
  have sub := hc.subset_left_of_subset_union op (ho d) disj cover ⟨z,hz,hz,he⟩
  intro x hx
  exact (residual_zero (hn x hx) (Y := Y) (d := d) (sub hx).2).2

#print axioms residual_det
#print axioms residual_deriv
#print axioms ratio_deriv
#print axioms unique_interval
end ADM.Quantum.HJ.Riccati
