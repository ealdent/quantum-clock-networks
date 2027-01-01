import LatticeLiftFrequency
import LatticeExactBase

/-! Uniform estimates for the real trace and divergence lift. An energy
identity works for every removed tensor solving the equations, without
choosing a preferred right inverse or dividing by a momentum component. -/
noncomputable section
namespace ADM.Quantum.LatticeExact
open Finset
open LatticeTT (Lattice removed radial freqSq moment longitudinal)
set_option maxHeartbeats 1100000

theorem record_pair (p : Lattice) (u : Vec ℝ) (a : ℝ) {Q : Tensor ℝ} (hs : Sym Q) :
    pair Q (removed p u a) = 2 * (∑ i, u i * radial p Q i) + a * diag Q := by
  have left : ∑ i, ∑ j, Q i j * ((p i:ℝ) * u j) = ∑ j, u j * radial p Q j := by
    rw [sum_comm]
    simp only [radial,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have right : ∑ i, ∑ j, Q i j * (u i * (p j:ℝ)) = ∑ i, u i * radial p Q i := by
    rw [sum_comm,← left]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [hs j i,mul_comm (u j)]
  have e : pair Q (longitudinal p u) = 2 * ∑ i, u i * radial p Q i := by
    simp only [pair,longitudinal,mul_add,sum_add_distrib,left,right,two_mul]
  rw [removed,pair_add,e,pair_mul,pair_comm Q delta,pair_delta]

theorem record_energy (p : Lattice) (u : Vec ℝ) (a : ℝ) :
    pair (removed p u a) (removed p u a) =
      2 * freqSq p * (∑ i, u i ^ 2) + 2 * (moment p u + a)^2 + a^2 := by
  rw [record_pair p u a (LatticeTT.removed_sym p u a),LatticeTT.removed_trace]
  have e : ∑ i, u i * radial p (removed p u a) i =
      freqSq p * (∑ i, u i^2) + (moment p u + a) * moment p u := by
    unfold moment
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [LatticeTT.removed_radial]
    unfold moment
    ring
  rw [e]
  ring

theorem entry_sq (Q : Tensor ℝ) (i j : I) : Q i j ^ 2 ≤ pair Q Q := by
  simp only [pair,← pow_two]
  exact (single_le_sum (f := fun l => Q i l ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ j)).trans (single_le_sum
      (f := fun k => ∑ l, Q k l ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))

theorem trace_bound {p : Lattice} {d a : ℝ} {u : Vec ℝ}
    (ht : diag (removed p u a) = d) (hd : radial p (removed p u a) = 0) (i j : I) :
    |removed p u a i j| ≤ |d| := by
  have e := record_pair p u a (LatticeTT.removed_sym p u a)
  simp only [ht,hd,Pi.zero_apply,mul_zero,sum_const_zero,zero_add] at e
  have h : a^2 ≤ pair (removed p u a) (removed p u a) := by
    rw [record_energy]
    have hp := LatticeTT.freqSq_nonneg p
    exact le_add_of_nonneg_left (by positivity)
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs,sq_abs]
  refine (entry_sq _ i j).trans ?_
  nlinarith [sq_nonneg (a-d)]

theorem trace_record {p : Lattice} (hp : p ≠ 0) (d : ℝ) :
    ∃ u a, diag (removed p u a) = d ∧ radial p (removed p u a) = 0 ∧
      ∀ i j, |removed p u a i j| ≤ 100 * |d| := by
  obtain ⟨u,a,ht,hd⟩ := LatticeLift.invert_frequency hp d 0
  exact ⟨u,a,ht,hd,fun i j => (trace_bound ht hd i j).trans
    (le_mul_of_one_le_left (abs_nonneg _) (by norm_num))⟩

theorem frequency_cost {p : Lattice} (hp : p ≠ 0) :
    (1 + ∑ i, |(p i:ℝ)|)^2 ≤ 12 * freqSq p := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  change p i ≠ 0 at hi
  have ha : 1 ≤ |(p i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hm : 1 ≤ ∑ j, |(p j:ℝ)| :=
    ha.trans (single_le_sum (f := fun j => |(p j:ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i))
  have e : (∑ j, |(p j:ℝ)|)^2 ≤ 3 * freqSq p := by
    have f (x y z : ℝ) : (x+y+z)^2 ≤ 3 * (x^2+y^2+z^2) := by
      nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
    simpa only [Fin.sum_univ_three,freqSq,sq_abs] using
      f |(p 0:ℝ)| |(p 1:ℝ)| |(p 2:ℝ)|
  nlinarith [sq_nonneg (1 - ∑ j, |(p j:ℝ)|)]

theorem div_bound {p : Lattice} (hp : p ≠ 0) {d a : ℝ} {u : Vec ℝ} {l : I}
    (ht : diag (removed p u a) = 0)
    (hd : radial p (removed p u a) = (fun j => if j = l then d else 0)) (i j : I) :
    |removed p u a i j| ≤ 5 * (|d| / (1 + ∑ k, |(p k:ℝ)|)) := by
  let Q := removed p u a
  have e : pair Q Q = 2 * (u l * d) := by
    rw [record_pair p u a (LatticeTT.removed_sym p u a),hd,ht]
    simp [mul_ite]
  have hf := LatticeTT.freqSq_pos hp
  have h : 2 * freqSq p * u l ^ 2 ≤ pair Q Q := by
    rw [record_energy]
    have he : u l^2 ≤ ∑ i, u i^2 :=
      single_le_sum (f := fun i => u i^2) (fun _ _ => sq_nonneg _) (mem_univ l)
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * freqSq p)).trans
      (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (sq_nonneg _)))
  have b : freqSq p * pair Q Q ≤ 2 * d^2 := by
    have z := mul_le_mul_of_nonneg_left h hf.le
    rw [e] at z ⊢
    nlinarith [sq_nonneg (freqSq p * u l - d)]
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,mul_pow,sq_abs]
  calc
    _ ≤ pair Q Q * (12 * freqSq p) := mul_le_mul (entry_sq Q i j) (frequency_cost hp)
      (sq_nonneg _) ((sq_nonneg _).trans (entry_sq Q i j))
    _ ≤ _ := by nlinarith [sq_nonneg d]

theorem div_record {p : Lattice} (hp : p ≠ 0) (d : ℝ) (l : I) :
    ∃ u a, diag (removed p u a) = 0 ∧
      radial p (removed p u a) = (fun j => if j = l then d else 0) ∧
      ∀ i j, |removed p u a i j| ≤ 100 * (|d|/(1 + ∑ k, |(p k : ℝ)|)) := by
  obtain ⟨u,a,ht,hd⟩ := LatticeLift.invert_frequency hp 0 (fun j => if j = l then d else 0)
  refine ⟨u,a,ht,hd,fun i j => (div_bound hp ht hd i j).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

#print axioms record_energy
#print axioms trace_bound
#print axioms trace_record
#print axioms div_bound
#print axioms div_record
end ADM.Quantum.LatticeExact
