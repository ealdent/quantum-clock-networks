import TorusConeUpperAmplitude

/-! # A summable envelope with two free momentum slots -/
noncomputable section
namespace ADM.Quantum.TorusCone.Upper
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open LatticeTT (freq TT tensor pol projectTT)
open TensorForm (Ray Forward forward_ne)
open ScaleTT (waveTrace waveMomentum)
open LatticeReduced (kineticCubic curvatureCubic dual stiffness)
open EinsteinVertex (vertex angular k₁ k₂ k₃ A₁ A₂ A₃ tt₁ tt₂ tt₃)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

open TorusQuantum (Occ wave wave_card pure_wave global_sector model momentum momentum_zero Width)
open TorusForm (Block neutral_mem energy energy_ge column power power_pos mass)
open LatticeChart (Coord unitCoord Input Inside field field_scale)
open ScaleTT (WidthBound)
open HJ.TensorCubic.Window (pol_bound)
variable {S : Finset Site} {c s r : ℝ} {J : ℕ}

open ScaleTT (Mode Frame)
open Bargmann (weight weight_pos)

open Real
variable {p x y z : ℝ}

/-- Dropping the largest vector costs only a finite multiplicity. The other
two frequencies can be arbitrarily small in comparison with the largest. -/
theorem pair_bound (hp : 7 < p) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : x ≤ z) (hb : y ≤ z) :
    1 / ((x+y+z)^(p-4) * (x*y*z)) ≤ x^(-((p-1)/2)) * y^(-((p-1)/2)) := by
  rw [rpow_neg hx.le,rpow_neg hy.le,← mul_inv,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  let t := (p-3)/2
  have ht : 0 ≤ t := by unfold t; linarith
  have dx := rpow_le_rpow hx.le ha ht
  have dy := rpow_le_rpow hy.le hb ht
  have dz := rpow_le_rpow hz.le (show z ≤ x+y+z by linarith) (show 0 ≤ p-4 by linarith)
  rw [show (p-1)/2 = t+1 by unfold t; ring,rpow_add_one hx.ne',rpow_add_one hy.ne']
  calc
    x ^ t * x * (y ^ t * y) = x ^ t * y ^ t * (x*y) := by ring
    _ ≤ z ^ t * z ^ t * (x*y) := mul_le_mul_of_nonneg_right
      (mul_le_mul dx dy (by positivity) (by positivity)) (by positivity)
    _ = z ^ (p-4) * (x*y*z) := by
      rw [← rpow_add hz,show t+t = p-4+1 by unfold t; ring,rpow_add_one hz.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right dz (by positivity)

theorem energy_eq {μ : Block S J} {i j k : Mode S} (h : μ.val = wave ↑[i,j,k]) :
    energy μ.val = 1 + (rate i + rate j + rate k) := by
  rw [h]
  simp only [energy,wave,Multiset.map_coe,List.map_cons,List.map_nil,Multiset.sum_coe,
    List.sum_cons,List.sum_nil,add_zero,add_assoc]
  rfl

theorem envelope {A D : ℝ} (hd : 0 < D) (hp : 7 < p) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (ha : x ≤ z) (hb : y ≤ z) (h : A ≤ D*(x+y+z)^4/(x*y*z)) :
    A / (1+(x+y+z))^p ≤ D * (x^(-((p-1)/2)) * y^(-((p-1)/2))) := by
  have ht := add_pos (add_pos hx hy) hz
  have he := rpow_le_rpow ht.le (le_add_of_nonneg_left zero_le_one) (show 0 ≤ p by linarith)
  apply (div_le_div₀ (by positivity) h (by positivity) he).trans
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (pair_bound hp hx hy hz ha hb) hd.le)
  rw [rpow_sub ht,show (4 : ℝ) = ↑(4:ℕ) by norm_num,rpow_natCast]
  field_simp

#print axioms pair_bound
#print axioms envelope

end ADM.Quantum.TorusCone.Upper
