import TorusGravitonWedgeBase

/-! # Controlled linearization of the exact Euclidean lattice frequency

The estimate follows by comparing squares. There is no asymptotic
expansion assumption on the exact propagating modes.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open LatticeCharge (Site idx)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Wedge

theorem linear_error {X R r j : ℝ} (hX : 0 ≤ X) (hXR : X ≤ R) (hR : 0 < R)
    (hr : 0 ≤ r) (hj : 0 ≤ j) (eq : r^2 = R^2 + 2*X*j + j^2) :
    |r - (R + (X/R)*j)| ≤ j^2 / R := by
  let p := X/R
  let q := R+p*j
  have hp : 0 ≤ p := by unfold p; positivity
  have h₁ : p ≤ 1 := (div_le_one hR).mpr hXR
  have hq : R ≤ q := le_add_of_nonneg_right (mul_nonneg hp hj)
  have eq' : r^2 - q^2 = j^2 - (p*j)^2 := by
    have hf : R*p = X := mul_div_cancel₀ _ hR.ne'
    unfold q
    rw [eq]
    linear_combination -2*j * hf
  have hc : (p*j)^2 ≤ j^2 :=
    pow_le_pow_left₀ (mul_nonneg hp hj) (mul_le_of_le_one_left hj h₁) 2
  have he : q ≤ r := le_of_sq_le_sq (by linarith only [eq',hc]) hr
  change |r-q| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr he),le_div_iff₀ hR]
  refine (mul_le_mul_of_nonneg_left (show R ≤ r+q by linarith only [hr,hq])
    (sub_nonneg.mpr he)).trans ?_
  nlinarith only [eq',sq_nonneg (p*j)]

def base (n : ℕ) (u : ℕ × ℕ) := siteFreq (point n u 0)
def slope (n : ℕ) (u : ℕ × ℕ) := ((n:ℝ)^4+1) / base n u

variable {n : ℕ} {u : ℕ × ℕ}

theorem base_bounds (hu : u ∈ rows n) :
    (n:ℝ)^5 ≤ base n u ∧ base n u ≤ 4*(n:ℝ)^5 :=
  freq_bounds hu (pow_pos (pos_of_row hu) _)

theorem base_pos (hu : u ∈ rows n) : 0 < base n u :=
  (pow_pos (Nat.cast_pos.mpr (pos_of_row hu)) _).trans_le (base_bounds hu).1

theorem abscissa_le (n : ℕ) (u : ℕ × ℕ) : (n:ℝ)^4+1 ≤ base n u := by
  rw [base,freq_eq,Nat.cast_zero,add_zero,Real.le_sqrt (by positivity) (by positivity)]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem slope_bounds (hu : u ∈ rows n) :
    1 / (4*(n:ℝ)) ≤ slope n u ∧ slope n u ≤ 2 / (n:ℝ) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast pos_of_row hu
  have hp : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have hr := base_pos hu
  obtain ⟨hx,hy⟩ := base_bounds hu
  rw [slope,div_le_div_iff₀ (by positivity) hr,div_le_div_iff₀ hr hp]
  constructor
  · nlinarith only [hy,hp]
  have he := one_le_pow₀ hn (n:=4)
  nlinarith only [hx,mul_le_mul_of_nonneg_right he hp.le]

theorem approximation (hu : u ∈ rows n) {j : ℕ} (hj : j < n^2) :
    |siteFreq (point n u j) - (base n u + slope n u * j)| ≤ 1 / (n:ℝ) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (pos_of_row hu)
  have hj' : (j:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hj.le
  have hf : 0 ≤ siteFreq (point n u j) := (siteFreq_pos _).le
  have hr := base_pos hu
  have eq : siteFreq (point n u j)^2 = base n u ^ 2 + 2*((n:ℝ)^4+1)*j + (j:ℝ)^2 := by
    rw [base,freq_eq,freq_eq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    push_cast
    ring
  refine (linear_error (by positivity) (abscissa_le n u) hr hf (Nat.cast_nonneg j) eq).trans ?_
  rw [div_le_div_iff₀ hr hp,one_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj' 2) hp.le).trans
    ((show ((n:ℝ)^2)^2 * n = (n:ℝ)^5 by ring).trans_le (base_bounds hu).1)

#print axioms linear_error
#print axioms slope_bounds
#print axioms approximation
end Wedge

end ADM.Quantum.Osgood.Pair
