import Formal.ClockWindowCertRobust

/-!
Use one matrix row for normalization and one row per cosine.
A nonnegative solution gives the convex-hull condition, so there
are no additional complex moment constraints to check.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Real
variable {A G I : Type} [Fintype A]
variable {E : I → ℝ} {a L H r : ℝ} {ω : G → ℝ}

open Matrix

def target : Option G → ℝ
  | none => 1
  | some _ => 0

def moments (ω : G → ℝ) (t : Option G → ℝ) : Matrix (Option G) (Option G) ℝ :=
  Matrix.of fun i j => match i with
    | none => 1
    | some g => cos (ω g * t j)

theorem solve [Fintype G] {t p : Option G → ℝ}
    (d : ∀ i, t i ∈ Set.Icc 0 r) (h : moments ω t *ᵥ p = target)
    (u : ∀ i, 0 ≤ p i) : feasible ω r := by
  have a := congrFun h none
  simp only [moments,mulVec,dotProduct,of_apply,one_mul,target] at a
  have e : ∑ i, p i • curve ω (t i) = 0 := by
    funext g
    have v := congrFun h (some g)
    simp only [moments,mulVec,dotProduct,of_apply,target] at v
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,curve,Pi.zero_apply]
    simpa only [mul_comm] using v
  unfold feasible
  rw [← e]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => u i) a
    fun i _ => subset_convexHull ℝ _ ⟨_,d i,rfl⟩

end ClockNetwork.WindowCert
