import TorusAtlasProjectSeries
import TorusAtlasProjectSine

/-! # Rapid decay in every derivative under arbitrary finite-site exhaustion -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Project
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

open TensorForm (K K_pos)
open LatticeAtlas (group_sites)
variable {x : Data}

theorem reconstruction {A : Tensor R} (ha : Free A) :
    synth (TorusModuli.project A) (readout_rapid A) = A :=
  free_ext (synth_free _ _) ha (synth_hom _ _) (synth_wave _ _)

def two (f : Index → ℝ) (i : Site) := f (idx i 0) + f (idx i 1)

def sectionTT (S : Finset Site) (h : Hom) (x : Data) : Tensor R :=
  uniform h + ∑ i ∈ S, (piece x (idx i 0) + piece x (idx i 1))

def weighted (x : Data) (js : List I) (m : ℕ) (i : Index) := K i ^ m * bound x js i

theorem weighted_sum (hx : Rapid x) (js : List I) (m : ℕ) : Summable (weighted x js m) := by
  refine ((hx (m + js.length)).mul_left (2:ℝ)).congr fun i => ?_
  rw [weighted,bound,pow_add]
  ring

private theorem remainder {v m : Site → ℝ} {a b r : ℝ} (hv : HasSum v a) (hm : HasSum m b)
    (hr : 0 ≤ r) (S : Finset Site) (hl : ∀ i ∉ S, r * |v i| ≤ m i) :
    r * |(∑ i ∈ S, v i) - a| ≤ b - ∑ i ∈ S, m i := by
  classical
  have mask (f : Site → ℝ) : HasSum (fun i => if i ∈ S then f i else 0) (∑ i ∈ S, f i) := by
    simpa only [Finset.sum_ite_mem,Finset.inter_self] using
      (hasSum_sum_of_ne_finset_zero (s:=S) (f:=fun i => if i ∈ S then f i else 0)
        (fun i hi => if_neg hi) : HasSum _ _)
  have e := ((hv.sub (mask v)).mul_left r).norm_le_of_bounded (hm.sub (mask m))
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hr] at e
  rw [abs_sub_comm]
  apply e
  intro i
  by_cases hi : i ∈ S
  · simp [hi]
  simpa only [if_neg hi,sub_zero] using hl i hi

/-- All omitted frequencies are at least L. -/
def Above (S : Finset Site) (L : ℝ) : Prop := ∀ i ∉ S, L ≤ K (idx i 0)

theorem tail (h : Hom) (hx : Rapid x) (a b : I) (js : List I) (S : Finset Site)
    (y : Point) (m : ℕ) {L : ℝ} (hL : 0 ≤ L) (hu : Above S L) :
    L^m * |eval y (partials js (sectionTT S h x a b)) - eval y (partials js (synth h hx a b))| ≤
      (∑' i, weighted x js m i) - ∑ i ∈ S, two (weighted x js m) i := by
  simp only [sectionTT,synth,Pi.add_apply,Finset.sum_apply,map_sum,map_add,add_sub_add_left_eq_sub]
  refine remainder (group_sites (jet_sum hx a b js y)) (group_sites (weighted_sum hx js m).hasSum)
    (pow_nonneg hL _) S ?_
  intro i hi
  have aux (j : Fin 2) :
      L ^ m * |eval y (partials js (piece x (idx i j) a b))| ≤ weighted x js m (idx i j) :=
    mul_le_mul (pow_le_pow_left₀ hL (hu i hi) m) (jet_bound x a b js _ _) (abs_nonneg _)
      (pow_nonneg (K_pos _).le _)
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hL m)).trans ?_
  rw [mul_add]
  exact add_le_add (aux 0) (aux 1)

#print axioms tail
#print axioms reconstruction
end ADM.Quantum.TorusAtlas.Project
