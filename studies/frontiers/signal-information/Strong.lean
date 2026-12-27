import Frontiers.signal_information.extensions.Replacement

/-! The quadratic term in the scalar entropy series controls
the distance to an optimal Gram matrix, even at the singular boundary. -/
namespace SignalRead
open SignalInfo SignalLab Matrix Finset
noncomputable section

variable {n : ℕ} {G H : RMat (Fin n)} {t : ℝ}

def between (G H : RMat (Fin n)) (t : ℝ) := (1-t) • G + t • H

def deviation (G H : RMat (Fin n)) := ∑ i, ∑ j, (G i j - H i j)^2

theorem zero_deviation (e : deviation G H ≤ 0) : G = H := by
  ext i j
  have a : (G i j - H i j)^2 ≤ deviation G H :=
    (single_le_sum (f := fun k => (G i k - H i k)^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (fun k _ => sum_nonneg (fun l _ => sq_nonneg (G k l - H k l))) (mem_univ i))
  nlinarith

theorem contraction_of_mass (ps : G.PosSemidef) (tr : G.trace = 1) :
    (1-G).PosSemidef := by
  let U : RMat (Fin n) := ps.isHermitian.eigenvectorUnitary
  let q := ps.isHermitian.eigenvalues
  have h : G = U * diagonal q * Uᴴ := by
    simpa [U,q,Matrix.star_eq_conjTranspose] using ps.isHermitian.spectral_theorem
  have r : U * Uᴴ = 1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp ps.isHermitian.eigenvectorUnitary.property
  have a : ∑ i, q i = 1 := by
    simpa [q] using ps.isHermitian.trace_eq_sum_eigenvalues.symm.trans tr
  have l (i : Fin n) : q i ≤ 1 :=
    (single_le_sum (f:=q) (fun j _ => ps.eigenvalues_nonneg j) (mem_univ i)).trans_eq a
  have b : (diagonal fun i => 1-q i).PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (l i))
  have c := b.mul_mul_conjTranspose_same U
  rw [← diagonal_sub,diagonal_one,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,r,← h] at c
  exact c

theorem mix_identity (G H : RMat (Fin n)) (t : ℝ) :
    1-between G H t = between (1-G) (1-H) t := by
  unfold between
  module

theorem mix_square (A B : RMat (Fin n)) (t : ℝ) :
    (1-t) * (A^2).trace + t * (B^2).trace - ((between A B t)^2).trace =
      t * (1-t) * ((A-B)^2).trace := by
  simp only [between,pow_two,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_sub,trace_smul,smul_eq_mul]
  ring

theorem dev_trace (s : G.IsHermitian) (r : H.IsHermitian) :
    (((1-G)-(1-H))^2).trace = deviation G H := by
  have a : (1-G)-(1-H) = H-G := by abel
  rw [a,pow_two]
  simp only [Matrix.trace,deviation,diag_apply,Matrix.mul_apply,Matrix.sub_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have b : G j i = G i j := by simpa using s.apply i j
  have c : H j i = H i j := by simpa using r.apply i j
  rw [b,c]
  ring

def cost (G : RMat (Fin n)) (k : ℕ) :=
  ((1-G)^(k+2)).trace / (((k+2:ℕ):ℝ)*((k+1:ℕ):ℝ))

theorem cost_sum (h : G.PosSemidef) (a : G.trace = 1) :
    HasSum (cost G) ((n:ℝ)-1-seriesEntropy G) := by
  rw [seriesEntropy_eq_vNEntropy h a]
  exact seriesEntropy_hasSum h a

theorem cost_convex (ps : G.PosSemidef) (tr : G.trace = 1)
    (qs : H.PosSemidef) (ur : H.trace = 1) (x : 0 ≤ t) (y : t ≤ 1) (k : ℕ) :
    cost (between G H t) k ≤ (1-t) * cost G k + t * cost H k := by
  unfold cost
  rw [mix_identity,← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right
    (trace_pow_convex (contraction_of_mass ps tr) (contraction_of_mass qs ur) x y (k+2))
    (by positivity)

theorem strong_entropy (ps : G.PosSemidef) (tr : G.trace = 1)
    (qs : H.PosSemidef) (ur : H.trace = 1) (x : 0 ≤ t) (y : t ≤ 1) :
    (1-t) * seriesEntropy G + t * seriesEntropy H + t * (1-t) * deviation G H / 2 ≤
      seriesEntropy (between G H t) := by
  have b : (between G H t).PosSemidef := (ps.smul (sub_nonneg.mpr y)).add (qs.smul x)
  have e : (between G H t).trace = 1 := by
    rw [between,trace_add,trace_smul,trace_smul,tr,ur,smul_eq_mul,smul_eq_mul]
    ring
  have L := (((cost_sum ps tr).mul_left (1-t)).add
    ((cost_sum qs ur).mul_left t)).sub (cost_sum b e)
  have a := L.summable.sum_le_tsum {0} (fun i _ => sub_nonneg.mpr
    (cost_convex ps tr qs ur x y i))
  rw [L.tsum_eq,sum_singleton] at a
  have z : (1-t)*cost G 0 + t*cost H 0 - cost (between G H t) 0 =
      t*(1-t)*deviation G H/2 := by
    unfold cost
    rw [mix_identity,← dev_trace ps.isHermitian qs.isHermitian,← mix_square]
    norm_num
    ring
  rw [z] at a
  linarith

end
end SignalRead
