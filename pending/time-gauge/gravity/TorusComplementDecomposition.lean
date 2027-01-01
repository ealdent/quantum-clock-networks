import TorusComplementSplit

/-! # Every smooth complementary tensor is a flat lapse plus strain -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Complementary
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open Project (Rapid readout readout_rapid total total_free synth_wave)
open TensorForm (K K_pos K_ge_one Ray Forward forward_ne shift)
open LatticeGauge (parts strain strain_entry)
open TorusLapse (flatGauge metricRate Cap)
open TorusMetric (drift bend)
variable {s c : ℝ} {d : State} {u : Atlas s c}

open Finset
open LatticeGauge (normSq square)
variable {A h Z : Tensor R} {n : ℝ}

theorem norm_zero (e : avg (pair A A) = 0) : A = 0 := by
  funext i j
  apply avg_square
  have b : avg (A i j * A i j) ≤ avg (pair A A) := by
    simp only [pair,map_sum,← sq]
    exact (single_le_sum (f := fun k => avg ((A i k)^2))
      (fun _ _ => square _) (mem_univ j)).trans
      (single_le_sum (f := fun l => ∑ k, avg ((A l k)^2))
        (fun _ _ => sum_nonneg fun _ _ => square _) (mem_univ i))
  exact le_antisymm (b.trans_eq e) (by rw [← sq]; exact square _)

theorem flat_sym (f : R) (X : Vec R) : Sym (flatGauge f X) := by
  intro i j
  simp [flatGauge,strain_entry,delta,eq_comm,add_comm]

/-- The range of the flat metric gauge, with translations removed from the shift,
is the entire smooth TT complement. No analyticity condition enters the inverse. -/
theorem flat_surjective (ha : Complement A) :
    ∃ (f : R) (X : Vec R), (∀ j, avg (X j) = 0) ∧ A = flatGauge f X := by
  obtain ⟨f,X,hm,ht,hv⟩ := trace_div (pair delta A) (divT chart A)
    (by intro j; simp only [divT,map_sum,stokes,sum_const_zero])
  refine ⟨f,X,hm,?_⟩
  let B := A - flatGauge f X
  have hb : Free B := by
    refine ⟨?_,?_,?_⟩
    · intro i j
      simp only [B,Pi.sub_apply,ha.sym i j,flat_sym f X i j]
    · unfold B
      rw [pair_sub,ht,sub_self]
    · funext j
      simp only [B,divT,Pi.sub_apply,map_sub,sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun hv j).symm
  apply sub_eq_zero.mp
  apply norm_zero
  change avg (pair B (A - flatGauge f X)) = 0
  rw [pair_sub,map_sub,ha.cut B hb.sym hb.trace hb.div,pair_comm B,TorusLapse.cut_flat hb,sub_self]

/-- Testing against the same gauge which synthesizes the complement gives
a coercive estimate even in the presence of the transport term. -/
theorem dual_bound (ha : Complement A) (hh : Free h) (hn : 0 ≤ n)
    (hb : ∀ x, Cap x h n) (hz : ∀ x, Cap x Z n) :
    ∃ (f : R) (X : Vec R), (∀ j, avg (X j) = 0) ∧ A = flatGauge f X ∧
      (1-297*n)*avg (pair A A) ≤ avg (pair A (metricRate h Z f X)) := by
  obtain ⟨f,X,hm,he⟩ := flat_surjective ha
  refine ⟨f,X,hm,he,?_⟩
  have h₀ : Free (0 : Tensor R) := by simpa using hh.scale 0
  simpa only [sub_zero,← he] using TorusLapse.lower hh hn hb hz f X h₀

theorem weak_zero (ha : Complement A) (hh : Free h) (hn : 0 ≤ n) (hs : 297*n < 1)
    (hb : ∀ x, Cap x h n) (hz : ∀ x, Cap x Z n)
    (hw : ∀ f X, (∀ j, avg (X j) = 0) → avg (pair A (metricRate h Z f X)) = 0) :
    A = 0 := by
  obtain ⟨f,X,hm,_,he⟩ := dual_bound ha hh hn hb hz
  rw [hw f X hm] at he
  exact norm_zero (le_antisymm (nonpos_of_mul_nonpos_right he (sub_pos.mpr hs)) (normSq _))

#print axioms flat_surjective
#print axioms dual_bound
#print axioms weak_zero
end ADM.Quantum.TorusAtlas.Complementary
