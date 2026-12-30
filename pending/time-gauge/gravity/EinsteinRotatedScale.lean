import EinsteinRotatedKernel

/-! Dilation and rotation transport a TT polarization whenever the transformed
wave vector lands on the lattice. No global lattice automorphism is presumed. -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Rotate
open TorusSpace Filter Finset
open LatticeTT EinsteinVertex
open Flow.DeSitter Flow.DeSitter.Torus
open TensorForm (Ray Forward forward_ne)
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 850000

def Scales (O : Frame) (s : ℝ) (p q : Lattice) : Prop :=
  ∀ i, (q i : ℝ) = s * ∑ a, O.mat i a * (p a : ℝ)

variable {O : Frame} {s : ℝ} {p q r p' q' r' : Lattice}

theorem Scales.back (h : Scales O s p q) (j : I) :
    ∑ i, (q i : ℝ) * O.mat i j = s * (p j : ℝ) := by
  rw [← sum_hit (transpose O.mat) O.mat O.left (fun i => (p i : ℝ)) j, mul_sum]
  exact sum_congr rfl fun i _ => by rw [h, transpose]; ring

theorem Scales.tt (h : Scales O s p q) {A : Tensor ℝ} (ha : TT p A) :
    TT q (rot O A) := by
  refine ⟨both_sym _ ha.1, (rot_diag O A).trans ha.2.1, fun j => ?_⟩
  rw [rot, both_act]
  change ∑ i, (q i : ℝ) * (∑ l, O.mat i l * act A (transpose O.mat) l j) = 0
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, h.back]
  simp only [act, mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_eq_zero fun l _ => by rw [← sum_mul]; simp only [mul_assoc, ← mul_sum, ha.2.2, mul_zero, zero_mul]

theorem Scales.freq (h : Scales O s p q) (hs : 0 ≤ s) :
    LatticeTT.freq q = s * LatticeTT.freq p := by
  have he : freqSq q = s ^ 2 * freqSq p := by
    simp only [freqSq, sq (q _ : ℝ)]
    calc
      _ = ∑ i, (q i : ℝ) * (s * ∑ a, O.mat i a * (p a : ℝ)) :=
        sum_congr rfl fun i _ => congrArg ((q i : ℝ) * ·) (h i)
      _ = s ^ 2 * ∑ i, (p i : ℝ)^2 := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        calc
          _ = (∑ j, (q j : ℝ) * O.mat j i) * (s * (p i : ℝ)) := by
            rw [sum_mul]
            exact sum_congr rfl fun j _ => by ring
          _ = _ := by rw [h.back]; ring
  simp only [LatticeTT.freq, he, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

theorem Scales.plane_rot (h : Scales O s p q) (A : Tensor ℝ) :
    EinsteinVertex.plane q (rot O A) = s • trp O (EinsteinVertex.plane p A) := by
  have e (i : I) : EinsteinVertex.plane p A i = (p i : ℝ) • A := rfl
  funext i j k
  change (q i : ℝ) * rot O A j k = s * ∑ a, O.mat i a * rot O (EinsteinVertex.plane p A a) j k
  rw [h]
  simp only [e, rot, both_mul, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum, mul_assoc]

theorem factor_rot (hq : Scales O s q q') (hr : Scales O s r r') (A B C : Tensor ℝ) :
    EinsteinVertex.factor (rot O A) (rot O B) (rot O C) q' r' =
      s^2 * EinsteinVertex.factor A B C q r := by
  rw [EinsteinVertex.factor, EinsteinVertex.factor, hq.plane_rot, hr.plane_rot,
    kernel_mul₂, kernel_mul₃, rot_kernel, sq, mul_assoc]

theorem angular_rot (hp : Scales O s p p') (hq : Scales O s q q')
    (hr : Scales O s r r') (A B C : Tensor ℝ) :
    angular p' q' r' (rot O A) (rot O B) (rot O C) =
      s^2 * angular p q r A B C := by
  simp only [angular, factor_rot hq hr, factor_rot hr hq, factor_rot hp hr,
    factor_rot hr hp, factor_rot hp hq, factor_rot hq hp, mul_add]

#print axioms angular_rot
#print axioms Scales.tt
end ADM.Quantum.HJ.TensorCubic.Rotate
