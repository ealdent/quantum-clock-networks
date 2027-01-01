import TorusOrbitEnergyStatic
import TorusSmoothGain

/-! # Parseval identities for spatial derivatives of the infinite TT frame

Test the weak Fourier expansion against the positive Laplacian of a smooth
tensor. This keeps all derivatives on a test field until periodic integration
by parts and gives unconditional sums for both derivative energies.
-/
noncomputable section
namespace ADM.Quantum.Osgood
open TorusSpace
open LatticeLift (field_pair)
open LatticeAtlas (coefficient synthesize synthesis atom_pack)
open TensorForm (Index K K_ge_one)
open TorusAtlas (Coord frame frame_apply frame_read)
open TorusAtlas.Project (readout readout_eq)
open TorusAtlas.Smooth (twice readout_lap)

private def positiveLap (A : Tensor R) : Tensor R := -(∑ j, twice j A)

private theorem positiveLap_mean (A B : Tensor R) :
    avg (pair A (positiveLap B)) = -(∑ j, avg (pair A (twice j B))) := by
  rw [positiveLap, ← field_pair, map_neg, map_neg, field_pair, pair_sum, map_sum]

private theorem positiveLap_readout (A : Tensor R) (i : Index) :
    readout (positiveLap A) i = K i ^ 2 * readout A i := by
  rw [readout, positiveLap_mean]
  change -(∑ j, readout (twice j A) i) = _
  rw [← readout_lap, neg_mul, neg_neg]

private theorem positiveLap_pair (A B : Tensor R) :
    avg (pair A (positiveLap B)) =
      ∑ j, avg (pair (dT chart j A) (dT chart j B)) := by
  rw [positiveLap_mean, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := stokes j (pair A (dT chart j B))
  rw [dT_pair, map_add] at h
  exact (eq_neg_of_add_eq_zero_left h).symm

private theorem dT_positiveLap (j : I) (A : Tensor R) :
    dT chart j (positiveLap A) = positiveLap (dT chart j A) := by
  have h (B : Tensor R) : dT chart j (-B) = -dT chart j B :=
    funext fun a => funext fun b => map_neg (chart.d j) (B a b)
  rw [positiveLap, positiveLap, h, dT_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [twice, twice, dT_commute chart (dT chart i A) j i, dT_commute chart A j i]

private theorem frame_derivative (x : Coord) (j : I) :
    dT chart j (frame x) = dT chart j (synthesize x.2) := by
  have h : dT chart j (TorusModuli.uniform x.1) = 0 :=
    funext fun a => funext fun b => (TorusModuli.uniform_probe x.1).constant a b j
  rw [frame_apply, dT_add, h, zero_add]

private theorem frame_readout (x : Coord) (i : Index) :
    readout (frame x) i = coefficient x.2 i := by
  rw [readout_eq, TensorForm.amplitude, frame_read]

private theorem gradient_hasSum (x : Coord) (A : Tensor R) :
    HasSum (fun i : Index => coefficient x.2 i * (K i ^ 2 * readout A i))
      (∑ j, avg (pair (dT chart j (frame x)) (dT chart j A))) := by
  have h := (synthesis x.2).weak (positiveLap A)
  rw [field_pair, pair_comm, positiveLap_pair] at h
  simp only [frame_derivative]
  refine h.congr_fun fun i => ?_
  rw [← atom_pack, field_pair, pair_comm]
  change _ = coefficient x.2 i * readout (positiveLap A) i
  rw [positiveLap_readout]

theorem modalSlope_hasSum (x : Coord) :
    HasSum (fun i : Index => (K i * coefficient x.2 i)^2)
      (∑ i : I, avg (pair (dT chart i (frame x)) (dT chart i (frame x)))) := by
  refine (gradient_hasSum x (frame x)).congr_fun fun i => ?_
  rw [frame_readout]
  ring

theorem modalCurve_hasSum (x : Coord) :
    HasSum (fun i : Index => (K i ^ 2 * coefficient x.2 i)^2)
      (∑ i : I, ∑ j : I,
        avg (pair (dT chart i (dT chart j (frame x))) (dT chart i (dT chart j (frame x))))) := by
  have h := gradient_hasSum x (positiveLap (frame x))
  simp only [dT_positiveLap, positiveLap_pair, positiveLap_readout, frame_readout] at h
  rw [Finset.sum_comm]
  refine h.congr_fun fun i => ?_
  ring

theorem modalSlope_frame (x : Coord) :
    modalSlope x = ∑ i : I, avg (pair (dT chart i (frame x)) (dT chart i (frame x))) := by
  rw [modalSlope, stiffness_value]
  exact (modalSlope_hasSum x).tsum_eq

theorem modalCurve_frame (x : Coord) :
    modalCurve x = ∑ i : I, ∑ j : I,
      avg (pair (dT chart i (dT chart j (frame x))) (dT chart i (dT chart j (frame x)))) :=
  (modalCurve_hasSum x).tsum_eq

theorem modalSlope_le_modalCurve (x : Coord) : modalSlope x ≤ modalCurve x := by
  rw [modalSlope_frame, modalCurve_frame]
  refine hasSum_le (fun i => ?_) (modalSlope_hasSum x) (modalCurve_hasSum x)
  calc
    _ ≤ K i ^ 2 * (K i * coefficient x.2 i)^2 :=
      le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (K_ge_one i))
    _ = _ := by ring

#print axioms modalSlope_hasSum
#print axioms modalCurve_hasSum
#print axioms modalSlope_frame
#print axioms modalCurve_frame
#print axioms modalSlope_le_modalCurve
end ADM.Quantum.Osgood
