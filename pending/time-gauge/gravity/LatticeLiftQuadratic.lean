import LatticeLiftCurvature

/-! # Exact quadratic expansion of the shifted scalar constraint -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000

def kin (q A B : Tensor R) : R :=
  pair A (both q B) - half R * (pair q A * pair q B)

def residual (h : Tensor R) (c t : ℝ) (P : Tensor R) : R :=
  inv h t * kin (g (path h t)).q P P - (c/2:ℝ) • pair (g (path h t)).q P -
    vol h t * (g (path h t)).ric

theorem energy_eq (h : Tensor R) (c t : ℝ) (P : Tensor R) (hs : Sym P) :
    (g (path h t)).energy (initial (path h t) c P hs) (minimal (3*c^2/16)) =
      residual h c t P := by
  rw [initial_energy,sq]
  rfl

theorem kin_add_left (q A B C : Tensor R) : kin q (A+B) C = kin q A C + kin q B C := by
  simp only [kin,add_pair,pair_add]
  ring

theorem kin_add_right (q A B C : Tensor R) : kin q A (B+C) = kin q A B + kin q A C := by
  simp only [kin,both_add,pair_add]
  ring

theorem kin_scale_left (q A B : Tensor R) (a : ℝ) : kin q (a • A) B = a • kin q A B := by
  rw [kin,kin,rate_pair,pair_rate,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem kin_scale_right (q A B : Tensor R) (a : ℝ) : kin q A (a • B) = a • kin q A B := by
  have he : both q (a • B) = a • both q B := by
    funext i j
    simp only [both,Pi.smul_apply,mul_smul_comm,← Finset.smul_sum]
  rw [kin,kin,he,pair_rate,pair_rate,mul_smul_comm,mul_smul_comm,smul_sub]

theorem kin_zero_left (q B : Tensor R) : kin q 0 B = 0 := by
  simpa only [zero_smul] using kin_scale_left q 0 B 0

theorem kin_zero_right (q A : Tensor R) : kin q A 0 = 0 := by
  simpa only [zero_smul] using kin_scale_right q A 0 0

theorem MatrixTaylor.kinetic {h : Tensor R} {q A B : ℝ → Tensor R}
    (hq : MatrixTaylor h q) (ha : MatrixTaylor h A) (hb : MatrixTaylor h B) :
    Taylor h (fun t => kin (q t) (A t) (B t)) :=
  (ha.paired (hq.both hb)).sub ((Taylor.fixed .half_const).mul ((hq.paired ha).mul (hq.paired hb)))

/-- When adding a times L to P, the exact increment is a times this function. -/
def change (h : Tensor R) (c t : ℝ) (P L : Tensor R) (a : ℝ) :=
  let q := (g (path h t)).q
  inv h t * (kin q P L + kin q L P + a • kin q L L) - (c/2:ℝ) • pair q L

theorem residual_change (h : Tensor R) (c t : ℝ) (P L : Tensor R) (a : ℝ) :
    residual h c t (P + a • L) = residual h c t P + a • change h c t P L a := by
  simp only [residual,change,kin_add_left,kin_add_right,kin_scale_left,kin_scale_right,
    pair_add,pair_rate,mul_add,smul_sub,smul_add,mul_smul_comm]
  rw [smul_comm (c/2) a]
  abel

theorem change_zero (h : Tensor R) (c : ℝ) (L : Tensor R) :
    change h c 0 0 L 0 = -((c/2:ℝ) • pair delta L) := by
  simp only [change,kin_zero_left,kin_zero_right,zero_smul,add_zero,mul_zero,
    zero_sub,path_start,flat_q]

theorem change_reg {h : Tensor R} (hh : Transverse h) (c : ℝ) {P : ℝ → Tensor R}
    (hp : MatrixTaylor h P) {L : Tensor R} (hl : Fourier L) (n : ℕ) :
    Taylor h (fun t => change h c t (P t) L (t^n)) := by
  have hq := path_metric hh
  have hL := MatrixTaylor.fixed (h := h) hl
  exact (Taylor.inverse.mul (((hq.kinetic hp hL).add (hq.kinetic hL hp)).add
    ((hq.kinetic hL hL).param_mul n))).sub ((hq.paired hL).scale (c/2))

#print axioms energy_eq
#print axioms residual_change
#print axioms change_reg
end ADM.Quantum.LatticeLift
