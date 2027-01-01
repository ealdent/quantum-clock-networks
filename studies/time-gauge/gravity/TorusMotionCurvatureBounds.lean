import TorusMotionCurvaturePoint

/-! # Integrating the pointwise curvature estimates

The same pointwise sum of squares controls all first and second spatial
derivatives. Its mean costs at most the square of the specified H² norm.
For the mean-free test use only the first derivatives and Poincaré. -/
noncomputable section
namespace ADM.Quantum.Motion
open TorusSpace Finset Filter
open scoped Topology
open TorusAtlas (Atlas Ball)
open TorusLapse (Cap cap_mul cap_sum)
open TorusStaticCurv (ConnCap gradSq grad_bound linear_cap)
open EinsteinVertex (gradient raised)
open LatticeReduced (connectionLinear)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Curvature
variable {x : Point} {z w : Q} {X : Tensor R} {t m n : ℝ}

private def jetSq (X : Tensor R) : R :=
  gradSq X + ∑ i, gradSq (dT chart i X)

private theorem jet_bound (x : Point) (X : Tensor R) :
    ∃ m : ℝ, m ^ 2 = eval x (jetSq X) ∧ ConnCap x (gradient X) m ∧
      ∀ i, ConnCap x (gradient (dT chart i X)) m := by
  obtain ⟨a, _, e, h⟩ := grad_bound x X
  choose b _ eb hb using fun i => grad_bound x (dT chart i X)
  have hs : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have he : eval x (jetSq X) = a^2 + ∑ i, b i ^ 2 := by
    simp only [jetSq, map_add, map_sum, ← e, ← eb]
  let m := Real.sqrt (a^2 + ∑ i, b i ^ 2)
  have hm : m ^ 2 = a^2 + ∑ i, b i ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) hs)
  have ha : a ≤ m := le_of_sq_le_sq (by rw [hm]; exact le_add_of_nonneg_right hs)
    (Real.sqrt_nonneg _)
  have hu (i : I) : b i ≤ m := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [hm]
    exact (single_le_sum (f := fun j => b j ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))
  exact ⟨m, hm.trans he.symm, fun k => (h k).le ha, fun i k => (hb i k).le (hu i)⟩

private theorem jet_mean (X : Tensor R) : avg (jetSq X) ≤ H2 X ^ 2 := by
  have he : avg (jetSq X) = G X ^ 2 + J X ^ 2 := by
    simp only [jetSq, map_add, map_sum, J_sq_sum, G_sq, TorusStaticCurv.energy]
  rw [he, H2, H1]
  nlinarith only [sq_nonneg (M X), mul_nonneg (M_nonneg X) (G_nonneg X),
    mul_nonneg (M_nonneg X) (J_nonneg X), mul_nonneg (G_nonneg X) (J_nonneg X)]

private theorem scalar_bound {f S : R} {A N : ℝ} (ha : 0 ≤ A) (hn : 0 ≤ N)
    (hs : avg S ≤ N ^ 2)
    (hf : ∀ x, ∃ m : ℝ, m ^ 2 = eval x S ∧ |eval x f| ≤ A * m) :
    L f ≤ A * N := by
  apply le_of_sq_le_sq _ (mul_nonneg ha hn)
  rw [L_sq, mul_pow]
  refine le_trans (b := avg ((A^2 : ℝ) • S)) ?_ ?_
  · apply LatticeGauge.compare
    intro x
    obtain ⟨m, he, h⟩ := hf x
    rw [map_mul, map_smul, smul_eq_mul, ← he, ← mul_pow, ← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  · rw [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

private theorem grad_norm {f : R} {A : ℝ} (ha : 0 ≤ A)
    (hf : ∀ x m, ConnCap x (gradient X) m → |eval x f| ≤ A * m) :
    L f ≤ A * G X := by
  refine scalar_bound ha (G_nonneg X) (S := gradSq X) (G_sq X).ge ?_
  intro x
  obtain ⟨m, _, he, h⟩ := grad_bound x X
  exact ⟨m, he, hf x m h⟩

private theorem jet_norm {f : R} {A : ℝ} (ha : 0 ≤ A)
    (hf : ∀ x m, ConnCap x (gradient X) m →
      (∀ i, ConnCap x (gradient (dT chart i X)) m) → |eval x f| ≤ A * m) :
    L f ≤ A * H2 X := by
  have hn : 0 ≤ H2 X := add_nonneg (add_nonneg (M_nonneg X) (G_nonneg X)) (J_nonneg X)
  refine scalar_bound ha hn (jet_mean X) ?_
  intro x
  obtain ⟨m, he, h, hh⟩ := jet_bound x X
  exact ⟨m, he, hf x m h hh⟩

private theorem poincare {f : R} (hf : avg f = 0) : L f ≤ W (grad chart f) := by
  apply le_of_sq_le_sq _ (W_nonneg _)
  rw [L_sq, W_sq]
  refine (TorusInterpolation.poincare hf).trans (le_of_eq ?_)
  simp only [TorusAtlas.Complementary.lap_apply, mul_sum, map_sum, LatticeGauge.parts,
    ← sum_neg_distrib, neg_neg, dot, grad]

namespace Comparison

theorem strong (h : Comparison z w X t) : L (rho z) ≤ 1263600 * H2 X :=
  jet_norm (by norm_num) fun _ _ hm hh => (h.density hm hh).left

theorem weak (h : Comparison z w X t) (f : R) (hf : avg f = 0) :
    |avg (f * rho z)| ≤ 421848 * G X * W (grad chart f) := by
  have ha : L (EinsteinVertex.contract (g z).dens (g z).G (g z).G) ≤ 419904 * G X := by
    refine grad_norm (by norm_num) ?_
    intro x m hm
    simpa only [mul_one] using (h.quadratic hm (h.small x)).left
  have hb (i : I) : L ((g z).current (g z).G i) ≤ 648 * G X :=
    grad_norm (by norm_num) fun _ _ hm => h.current hm i
  have hd : |avg (dot (grad chart f) ((g z).current (g z).G))| ≤
      3 * (W (grad chart f) * (648 * G X)) := by
    rw [dot, map_sum]
    exact cap_sum fun i => (L_cs _ _).trans
      (mul_le_mul (L_d f i) (hb i) (L_nonneg _) (W_nonneg _))
  rw [smeared]
  refine (abs_sub _ _).trans ((add_le_add ((L_cs _ _).trans
    (mul_le_mul (poincare hf) ha (L_nonneg _) (W_nonneg _))) hd).trans (le_of_eq ?_))
  ring

theorem strong_diff (h : Comparison z w X t) :
    L (rho z - rho w) ≤ 1263600 * t * H2 X := by
  refine jet_norm (mul_nonneg (by norm_num) h.nonneg) ?_
  intro x m hm hh
  rw [mul_right_comm, mul_comm _ t]
  exact (h.density hm hh).diff

theorem action_diff (h : Comparison z w X t) :
    |EinsteinVertex.action z - EinsteinVertex.action w| ≤ 419904 * t * G X ^ 2 := by
  let F := EinsteinVertex.contract (g z).dens (g z).G (g z).G -
    EinsteinVertex.contract (g w).dens (g w).G (g w).G
  have hp (x : Point) : |eval x F| ≤ eval x ((419904 * t : ℝ) • gradSq X) := by
    obtain ⟨m, _, he, hm⟩ := grad_bound x X
    rw [map_smul, smul_eq_mul, ← he, sq, mul_right_comm, mul_comm _ t]
    exact (h.quadratic hm hm).diff
  rw [EinsteinVertex.gamma_gamma, EinsteinVertex.gamma_gamma, ← map_sub, G_sq,
    TorusStaticCurv.energy, ← smul_eq_mul, ← map_smul]
  refine abs_le.mpr ⟨?_, LatticeGauge.compare fun x => (abs_le.mp (hp x)).2⟩
  rw [← map_neg]
  exact LatticeGauge.compare fun x => by rw [map_neg]; exact (abs_le.mp (hp x)).1

#print axioms strong
#print axioms weak
#print axioms strong_diff
#print axioms action_diff
end Comparison
end Curvature
end ADM.Quantum.Motion
