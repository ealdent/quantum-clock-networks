import TorusSmoothCell

/-! # Integration by parts gives two inverse frequency factors at a time -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Smooth
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open Project (Rapid readout projection sectionTT piece)
open TensorForm (K K_ge_one K_pos)
open LatticeAtlas (site)
open TorusMetric
variable {s c t : ℝ} {d : State} {u : Atlas s c} {S : Finset Site}

open LatticeTT (freq_sq laplacian)
open LatticeCharge (partialField partial_skew)
open HJ.Sample (pair_symm)
variable {A : Tensor R}

def twice (j : I) (A : Tensor R) := dT chart j (dT chart j A)

theorem twice_exchange (A B : Tensor R) (j : I) :
    avg (pair A (twice j B)) = avg (pair (twice j A) B) := by
  rw [← field_pair,← field_pair,twice,twice,← partial_pack,← partial_pack,← partial_pack,
    ← partial_pack,partial_skew j (partialField j (packT B)) (packT A),
    pair_symm (partialField j (packT B)) (partialField j (packT A)),
    partial_skew j (packT B) (partialField j (packT A)),neg_neg]
  exact pair_symm _ _

theorem mode_lap (i : Index) :
    (∑ j, twice j (atomTT i)) = -(K i)^2 • atomTT i := by
  funext a b
  simp only [Finset.sum_apply,twice,dT,atomTT,K,freq_sq,Pi.smul_apply]
  exact laplacian _ _ _ _ _

theorem readout_lap (i : Index) (A : Tensor R) :
    -(K i)^2 * readout A i = ∑ j, readout (twice j A) i := by
  simp only [readout,twice_exchange (atomTT i) A]
  rw [← show avg (pair (-(K i)^2 • atomTT i) A) = -(K i)^2 * avg (pair (atomTT i) A) by
    rw [rate_pair,map_smul,smul_eq_mul],← mode_lap]
  simp only [← field_pair,map_sum,LinearMap.sum_apply]

theorem avg_le {f : R} {B : ℝ} (h : ∀ y, |eval y f| ≤ B) : |avg f| ≤ B := by
  by_contra! he
  let c := (|avg f|+B)/2
  have t : ∀ y, |eval y f| < c := fun y => (h y).trans_lt (by unfold c; linarith)
  have l := avg_pos (c • (1:R) + f) (fun y => by
    rw [map_add,map_smul,map_one,smul_eq_mul,mul_one]
    linarith [(abs_lt.mp (t y)).1])
  have u := avg_pos (c • (1:R) - f) (fun y => by
    rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one]
    exact sub_pos.mpr (abs_lt.mp (t y)).2)
  rw [map_add,map_smul,avg_one,smul_eq_mul,mul_one] at l
  rw [map_sub,map_smul,avg_one,smul_eq_mul,mul_one] at u
  have r : |avg f| < c := abs_lt.mpr ⟨by linarith,by linarith⟩
  unfold c at r
  linarith only [r,he]

theorem atom_bound (i : Index) (a b : I) (y : Point) : |eval y (atomTT i a b)| ≤ 2 := by
  change |eval y ((pol i.1.val i.2.1 a b) • sine _ _)| ≤ _
  rw [map_smul,smul_eq_mul,abs_mul,sine_eval]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
    (LatticeAtlas.pol_bound i a b)

theorem readout_bound {B : I → I → ℝ} (h : ∀ a b y, |eval y (A a b)| ≤ B a b)
    (i : Index) : |readout A i| ≤ ∑ a, ∑ b, 2 * B a b := by
  apply avg_le
  intro y
  simp only [pair,map_sum,map_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (atom_bound i a b y) (h a b y) (abs_nonneg _) (by norm_num)

#print axioms readout_lap
#print axioms readout_bound
end ADM.Quantum.TorusAtlas.Smooth
