import TorusLapseCost

/-! # The lapse and shift behind an individual removed Fourier tensor -/
noncomputable section
namespace ADM.Quantum.TorusLapse
open TorusSpace Filter
open LocalHessian (sine cosine)
open LatticeTT (Lattice freqSq tensor removed radial)
open LatticeLift (div_add tensor_trace tensor_div)
open LatticeChart
open LatticeGauge (strain strain_entry)
open LatticeAtlas (Free)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 930000

open Finset
open LatticeExact (record_pair record_energy frequency_cost)
open LatticeTT (freqSq_nonneg freqSq_pos removed_sym)
variable {p : Lattice} {u : Vec ℝ} {a d m : ℝ}

structure Record (p : Lattice) (u : Vec ℝ) (a m : ℝ) : Prop where
  scalar : |a| ≤ m
  shift : ∀ j, |u j| ≤ m
  der : ∀ i j, |u j * (p i:ℝ)| ≤ m
  mean : p = 0 → u = 0

theorem freq_lower (hp : p ≠ 0) : 1 ≤ freqSq p := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  change p i ≠ 0 at hi
  have ha : 1 ≤ |(p i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have he : 1 ≤ (p i:ℝ)^2 := by nlinarith [sq_abs (p i:ℝ)]
  exact he.trans (single_le_sum (f := fun i => (p i:ℝ)^2) (fun _ _ => sq_nonneg _)
    (mem_univ i))

theorem part_bounds (p : Lattice) (u : Vec ℝ) (a : ℝ) (j : I) :
    2 * freqSq p * u j ^ 2 + a^2 ≤ pair (removed p u a) (removed p u a) := by
  rw [record_energy]
  have he : u j ^ 2 ≤ ∑ k, u k ^ 2 :=
    single_le_sum (f := fun k => u k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
  have hp := freqSq_nonneg p
  apply add_le_add _ (le_refl _)
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*freqSq p)).trans
    (le_add_of_nonneg_right (by positivity))

theorem of_energy (hp : p ≠ 0) (hm : 0 ≤ m)
    (he : pair (removed p u a) (removed p u a) ≤ m^2) : Record p u a m := by
  have hf := freq_lower hp
  have ha (j : I) := (part_bounds p u a j).trans he
  have hu (j : I) : freqSq p * u j^2 ≤ m^2 := by
    nlinarith [ha j,mul_nonneg (freqSq_nonneg p) (sq_nonneg (u j)),sq_nonneg a]
  refine ⟨?_,?_,?_,fun h => (hp h).elim⟩
  · apply le_of_sq_le_sq _ hm
    rw [sq_abs]
    exact (le_add_of_nonneg_left (by positivity)).trans (ha 0)
  · intro j
    apply le_of_sq_le_sq _ hm
    rw [sq_abs]
    exact (le_mul_of_one_le_left (sq_nonneg _) hf).trans (hu j)
  · intro i j
    apply le_of_sq_le_sq _ hm
    rw [sq_abs,mul_pow,mul_comm]
    have hi : (p i:ℝ)^2 ≤ freqSq p :=
      single_le_sum (f := fun k => (p k:ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans (hu j)

theorem scalar_record (p : Lattice) (d : ℝ) :
    ∃ u a, Record p u a |d| ∧ diag (removed p u a) = d ∧ radial p (removed p u a) = 0 := by
  by_cases hp : p = 0
  · subst p
    refine ⟨0,d/3,⟨?_,?_,?_,fun _ => rfl⟩,?_,?_⟩
    · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
      linarith [abs_nonneg d]
    · intro j; simp
    · intro i j; simp
    · rw [LatticeTT.removed_trace]
      simp [LatticeTT.moment]
      ring
    · funext i; simp [radial]
  obtain ⟨u,a,ht,hv⟩ := LatticeLift.invert_frequency hp d 0
  refine ⟨u,a,of_energy hp (abs_nonneg _) ?_,ht,hv⟩
  have h := record_pair p u a (removed_sym p u a)
  simp only [ht,hv,Pi.zero_apply,mul_zero,sum_const_zero,zero_add] at h
  have hf := freqSq_nonneg p
  have h' := part_bounds p u a 0
  rw [sq_abs]
  nlinarith [mul_nonneg hf (sq_nonneg (u 0)),sq_nonneg (a-d)]

theorem vector_record (hp : p ≠ 0) (d : ℝ) (l : I) :
    ∃ u a, Record p u a (5 * |d| / (1 + ∑ k, |(p k:ℝ)|)) ∧ diag (removed p u a) = 0 ∧
      radial p (removed p u a) = (fun j => if j=l then d else 0) := by
  obtain ⟨u,a,ht,hv⟩ := LatticeLift.invert_frequency hp 0 (fun j => if j=l then d else 0)
  refine ⟨u,a,of_energy hp (by positivity) ?_,ht,hv⟩
  let P := removed p u a
  have h : pair P P = 2 * (u l * d) := by
    rw [record_pair p u a (removed_sym p u a),ht,hv]
    simp [mul_ite]
  have hf := freqSq_pos hp
  have hb : 2 * freqSq p * u l ^ 2 ≤ pair P P :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (part_bounds p u a l)
  have hc : freqSq p * pair P P ≤ 2 * d^2 := by
    have e := mul_le_mul_of_nonneg_left hb hf.le
    rw [h] at e ⊢
    nlinarith [sq_nonneg (freqSq p * u l - d)]
  have hn : 0 ≤ pair P P := le_trans (by positivity) hb
  rw [div_pow,le_div_iff₀ (by positivity),mul_pow,sq_abs]
  refine (mul_le_mul_of_nonneg_left (frequency_cost hp) hn).trans ?_
  nlinarith [sq_nonneg d]

#print axioms scalar_record
#print axioms vector_record
end ADM.Quantum.TorusLapse
