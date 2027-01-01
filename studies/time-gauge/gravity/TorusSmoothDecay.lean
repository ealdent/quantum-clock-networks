import TorusSmoothGain

/-! # A common summable Fourier majorant for all sufficiently large cuts -/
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

variable {C : Set State} {F : Mat State}

theorem twice_derivative (A : Tensor R) (j a b : I) (js : List I) :
    partials (js ++ [j,j]) (A a b) = partials js (twice j A a b) := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    change chart.d i (partials (js ++ [j,j]) (A a b)) = chart.d i (partials js (twice j A a b))
    rw [ih]

theorem LocalBound.twice_bound (hb : LocalBound C F) (j : I) :
    LocalBound C (fun d => twice j (F d)) := by
  intro a b js
  simpa only [twice_derivative] using hb a b (js ++ [j,j])

def Control (n : ℕ) (B : ℝ) (A : Tensor R) := ∀ i, K i ^ (2*n) * |readout A i| ≤ B

theorem control_next {A : Tensor R} {n : ℕ} {B : I → ℝ}
    (h : ∀ j, Control n (B j) (twice j A)) : Control (n+1) (∑ j, B j) A := by
  intro i
  have e : K i ^ 2 * |readout A i| = |∑ j, readout (twice j A) i| := by
    rw [← readout_lap,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (K i))]
  rw [Nat.mul_succ,pow_add,mul_assoc,e]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (pow_nonneg (K_pos _).le _)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h j i

theorem LocalBound.decay (hb : LocalBound C F) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ S in atTop, ∀ d ∈ C,
      Control n B (F (cutoff S d)) ∧ Control n B (F d) := by
  induction n generalizing F with
  | zero =>
    choose B bnd hB using fun a b => hb a b []
    refine ⟨∑ a, ∑ b, 2 * B a b,Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (by norm_num) (bnd _ _),?_⟩
    filter_upwards [eventually_all.mpr (fun a => eventually_all.mpr (hB a))] with S hs d hd
    simp only [Control,mul_zero,pow_zero,one_mul]
    exact ⟨fun i => readout_bound (fun a b y => (hs a b d hd y).1) i,
      fun i => readout_bound (fun a b y => (hs a b d hd y).2) i⟩
  | succ n ih =>
    choose B hn hB using fun j => ih (hb.twice_bound j)
    refine ⟨∑ j, B j, Finset.sum_nonneg fun j _ => hn j,?_⟩
    filter_upwards [eventually_all.mpr hB] with S hs d hd
    exact ⟨control_next fun j => (hs j d hd).1,control_next fun j => (hs j d hd).2⟩

theorem Control.majorant {A : Tensor R} {n : ℕ} {B : ℝ} (h : Control (n+2) B A) (i : Index) :
    K i ^ n * |readout A i| ≤ (1 / loss i) * B := by
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (loss_pos i),loss,mul_right_comm,← pow_add]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (K_ge_one i) (show n+4 ≤ 2*(n+2) by omega))
    (abs_nonneg _)).trans (h _)

#print axioms LocalBound.decay
#print axioms Control.majorant
end ADM.Quantum.TorusAtlas.Smooth
