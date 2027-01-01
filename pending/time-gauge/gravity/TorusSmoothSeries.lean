import TorusSmoothDominated

/-! # The derivative error is controlled by the weighted Fourier error -/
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

open Project (jet_sum jet_bound total total_expansion readout_rapid)
variable {x y : Data}

theorem rapid_keep (S : Finset Site) (hx : Rapid x) : Rapid (keepModes S x) := by
  intro n
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (pow_nonneg (K_pos i).le _) (abs_nonneg _)) (fun i => ?_) (hx n)
  rw [keepModes]
  split
  · exact le_rfl
  rw [abs_zero,mul_zero]
  exact mul_nonneg (pow_nonneg (K_pos i).le _) (abs_nonneg _)

theorem rapid_sub (hx : Rapid x) (hy : Rapid y) : Rapid (x - y) := by
  intro n
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (pow_nonneg (K_pos i).le _) (abs_nonneg _)) (fun i => ?_) ((hx n).add (hy n))
  simp only [Pi.sub_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg (K_pos _).le _)

theorem total_dist (hx : Rapid x) (hy : Rapid y) (a b : I) (js : List I) (z : Point) :
    |eval z (partials js (total hx a b)) - eval z (partials js (total hy a b))| ≤
      2 * mass js.length (x-y) := by
  have hs := (jet_sum hx a b js z).sub (jet_sum hy a b js z)
  apply hs.norm_le_of_bounded (((rapid_sub hx hy) js.length).hasSum.mul_left 2)
  intro i
  have e : piece (x-y) i a b = piece x i a b - piece y i a b := by
    exact congrFun (congrFun (sub_smul (x i) (y i) (atomTT i)) a) b
  rw [Real.norm_eq_abs,← map_sub,← map_sub,← e]
  exact jet_bound _ _ _ _ _ _

def nonconstant (S : Finset Site) (A : Tensor R) :=
  total (rapid_keep S (readout_rapid A))

def sectionField (S : Finset Site) (A : Tensor R) :=
  uniform (TorusModuli.project A) + nonconstant S A

theorem wave_section {x : LatticeChart.Coord S} (A : Tensor R)
    (hw : ∀ j : ↥S, ∀ b, x j b = readout A (idx j.val b)) :
    LatticeChart.field x = nonconstant S A := by
  classical
  have hr := total_expansion (rapid_keep S (readout_rapid A))
  have hx : keepModes S (readout A) = LatticeChart.extend x := by
    funext i
    simp only [keepModes,site,LatticeChart.extend]
    split
    · rename_i h
      exact (hw ⟨(i.1,i.2.1),h⟩ i.2.2).symm
    rfl
  have r : LatticeAtlas.Expansion (LatticeChart.extend x) (nonconstant S A) := by
    rw [← hx]
    exact hr
  exact r.finite.symm

theorem field_section {x : TorusModuli.Coord S} (A : Tensor R)
    (hm : ∀ j, x.1 j = TorusModuli.project A j)
    (hw : ∀ j : ↥S, ∀ b, x.2 j b = readout A (idx j.val b)) :
    TorusModuli.field x = sectionField S A := by
  rw [TorusModuli.field,funext hm,wave_section A hw]
  rfl

#print axioms total_dist
#print axioms field_section
end ADM.Quantum.TorusAtlas.Smooth
