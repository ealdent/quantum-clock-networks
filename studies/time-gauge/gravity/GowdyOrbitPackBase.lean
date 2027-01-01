import GowdyBeamWeight

/-! # One common Gowdy translation on a finite pure momentum excitation -/
noncomputable section
namespace ADM.Gowdy.OrbitPack
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
open Real (sin cos exp)
open Beam (circumference circumference_pos)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2900
set_option maxRecDepth 3200

def label (r x y : ℝ) : Label := ⟨0,r*x,0,r*y⟩

def data (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) : Modes :=
  ⟨fun i => if i ∈ S then label r (X i) (Y i) else origin,
    S.sup id + 1, fun i hi => if_neg (show i ∉ S by
      intro hm
      have h : i ≤ S.sup id := Finset.le_sup (f := id) hm
      omega)⟩

def input (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) : Sector := gen (data S X Y r)

/-- The normalized Haar projection uses a single angle for the entire product. -/
def projection (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) : fixed :=
  (circumference:ℂ)⁻¹ • avgMap (input S X Y r)

def weight (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) : ℝ := ‖projection S X Y r‖

def prepared (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) : fixed :=
  if weight S X Y r = 0 then Physical.vacuum else
    (weight S X Y r : ℂ)⁻¹ • projection S X Y r

def distanceSq (S : Finset ℕ) (X Y X' Y' : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ i ∈ S,
    ((X i - (cos (freq i * θ) * X' i + sin (freq i * θ) * Y' i))^2 +
     (Y i - (-sin (freq i * θ) * X' i + cos (freq i * θ) * Y' i))^2)

def budget (S : Finset ℕ) (X Y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ S, (freq i)^2 * ((X i)^2 + (Y i)^2)

def reserve (C : ℝ) : ℝ := exp (-C/4) / circumference

theorem reserve_pos (C : ℝ) : 0 < reserve C := div_pos (Real.exp_pos _) circumference_pos

theorem input_unit (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) : ‖input S X Y r‖ = 1 := by
  have h := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (input S X Y r)
  rw [input, gen_inner] at h
  change ‖gen (data S X Y r)‖ ^ 2 = 1 at h
  unfold input
  nlinarith only [h, norm_nonneg (gen (data S X Y r))]

theorem prepared_unit (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) :
    ‖prepared S X Y r‖ = 1 := by
  rw [prepared]
  split_ifs with h
  · exact vacuum_unit
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (show 0 ≤ weight S X Y r from norm_nonneg _)]
  exact inv_mul_cancel₀ h

theorem prepared_test (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) :
    prepared S X Y r ∈ test := by
  rw [prepared]
  split_ifs
  · exact test_vacuum
  exact test.smul_mem _ (test.smul_mem _ (packet (data S X Y r)).property)

theorem prepared_eq (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) :
    (weight S X Y r : ℂ) • prepared S X Y r = projection S X Y r := by
  unfold prepared
  split_ifs with h
  · rw [h, Complex.ofReal_zero, zero_smul]
    exact (norm_eq_zero.mp h).symm
  rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h), one_smul]

#print axioms label
#print axioms data
#print axioms input
#print axioms projection
#print axioms weight
#print axioms prepared
#print axioms distanceSq
#print axioms budget
#print axioms reserve
#print axioms reserve_pos
#print axioms input_unit
#print axioms prepared_unit
#print axioms prepared_test
#print axioms prepared_eq
end ADM.Gowdy.OrbitPack
