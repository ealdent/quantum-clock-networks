import SplitAxialRateArea

/-! # A single diagonal momentum coordinate in the actual lattice Hamiltonian -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

def varyP (z : Raw n) (x : Cell n) (i : I) (t : ℝ) : Raw n :=
  line z (hit (x,(i,i),true)) t

def bumpP (P : Tensor ℝ) (i : I) (t : ℝ) : Tensor ℝ :=
  fun j k => P j k + if j = i ∧ k = i then t else 0

theorem Flat.varyP {z : Raw n} (hz : Flat z) (x : Cell n) (i : I) (t : ℝ) :
    Flat (varyP z x i t) := by
  intro y j k
  simp [AxialData.varyP, line, hit, hz y j k]

theorem momentum_varyP (z : Raw n) (x y : Cell n) (i : I) (t : ℝ) :
    momentumAt (varyP z x i t) y =
      if y = x then bumpP (momentumAt z y) i t else momentumAt z y := by
  by_cases hy : y = x
  · rw [if_pos hy]
    funext j k
    by_cases hj : j = i <;> by_cases hk : k = i <;>
      simp [momentumAt, varyP, line, hit, bumpP, hy, hj, hk]
    ring
  rw [if_neg hy]
  funext j k
  simp [momentumAt, varyP, line, hit, hy]

/-- A local quadratic increment gives a one-coordinate derivative, with the
inverse averaging factor canceled by the canonical Poisson normalization. -/
theorem coord_of_increment (e : E) (z : Raw n) (x : Cell n) (i : I) (A B : ℝ)
    (h : ∀ (t : ℝ) (y : Cell n), read (varyP z x i t) y e =
      read z y e + if y = x then A * t + B * t^2 else 0) :
    count n * coord (e.grid n) (x,(i,i),true) z = A := by
  have step (t : ℝ) : e.grid n (varyP z x i t) =
      (count n)⁻¹ * ((∑ y, read z y e) + (A * t + B * t^2)) := by
    change (count n)⁻¹ * (∑ y, read (varyP z x i t) y e) = _
    simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  have hd : HasDerivAt (fun t => e.grid n (varyP z x i t)) ((count n)⁻¹ * A) 0 := by
    simp only [step]
    have hu := hasDerivAt_id' (0 : ℝ)
    simpa using ((((hu.const_mul A).add ((hu.pow 2).const_mul B)).const_add
      (∑ y, read z y e)).const_mul (count n)⁻¹)
  have hd' : coord (e.grid n) (x,(i,i),true) z = (count n)⁻¹ * A := hd.deriv
  rw [hd', ← mul_assoc, mul_inv_cancel₀ (count_pos n).ne', one_mul]

theorem kinetic_increment (P : Tensor ℝ) (i : I) (t : ℝ) :
    kineticNum delta (bumpP P i t) = kineticNum delta P +
      (2 * P i i - diag P) * t + t^2 / 2 := by
  have hd : det (delta : Tensor ℝ) = 1 := by simp +decide [det, delta]
  simp only [kineticNum, hd, delta_both, pair_delta, show half ℝ = 1 / 2 from rfl]
  fin_cases i <;> simp +decide [diag, pair, bumpP, Fin.sum_univ_three] <;> ring

#print axioms varyP
#print axioms bumpP
#print axioms Flat.varyP
#print axioms momentum_varyP
#print axioms coord_of_increment
#print axioms kinetic_increment

end ADM.Split.AxialData
