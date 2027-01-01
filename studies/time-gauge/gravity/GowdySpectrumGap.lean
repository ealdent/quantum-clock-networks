import GowdySpectrumDiscrete

/-!
# The physical gap

Every non-vacuum balanced string has at least two excitations. The
bound is attained by a pair of opposite circular quanta at a frequency
minimizer. No monotonicity assumption on the integrated frequencies.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


namespace Occupation

def particles (w : Pattern) : ℕ := ∑ i ∈ w.support, Circular.count (w i)

theorem two_particles {w : Balanced} (hne : w ≠ empty) : 2 ≤ particles w.val := by
  have hn : w.val ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  by_cases h : ∃ j ∈ w.val.support, j ≠ i
  · obtain ⟨j,hj,hji⟩ := h
    have hsub : ({j,i} : Finset ℕ) ⊆ w.val.support := by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hj
      · exact hi
    have he := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k => Circular.count (w.val k)) hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by simpa using hji), Finset.sum_singleton] at he
    exact le_trans (Nat.add_le_add (count_pos hj) (count_pos hi)) he
  · have e : w.val.support = {i} := by
      ext j
      exact ⟨fun hj => Finset.mem_singleton.mpr (Classical.byContradiction fun hn => h ⟨j,hj,hn⟩),
        fun hj => (Finset.mem_singleton.mp hj).symm ▸ hi⟩
    have he := w.property
    rw [momentum,e,Finset.sum_singleton,mul_eq_zero] at he
    have eq := he.resolve_right (freq_pos _).ne'
    rw [Circular.charge,sub_eq_zero] at eq
    have ee := Nat.cast_injective (R := ℝ) eq
    have hc := count_pos hi
    rw [particles,e,Finset.sum_singleton]
    unfold Circular.count at *
    omega

theorem pair_ne : ((1,1) : ℕ × ℕ) ≠ 0 := by decide

def pairAt (i : ℕ) : Balanced :=
  ⟨Finsupp.single i (1,1),by
    rw [momentum,Finsupp.support_single_ne_zero _ pair_ne,Finset.sum_singleton,
      Finsupp.single_eq_same]
    simp [Circular.charge]⟩

theorem pair_energy (A : Prescription) (i : ℕ) :
    eigenvalue A (pairAt i) = edge A + 4 * frequency (A.F i) / Back.period := by
  unfold eigenvalue edge excess pairAt
  dsimp only
  rw [Finsupp.support_single_ne_zero _ pair_ne,Finset.sum_singleton,Finsupp.single_eq_same]
  simp only [Circular.count,Nat.cast_add,Nat.cast_one]
  ring

end Occupation

open Occupation
namespace Strict
variable {A : Prescription} (h : Strict A)

include h

omit h in
theorem particles_lower (w : Balanced) (m : ℝ)
    (hmin : ∀ i, m ≤ frequency (A.F i)) :
    2*m*particles w.val ≤ excess A w.val := by
  unfold particles excess
  rw [Nat.cast_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hmin i) (by norm_num)) (by positivity)

omit h in
theorem above_ground {w : Balanced} (hne : w ≠ empty) (m : ℝ) (hm : 0 ≤ m)
    (hmin : ∀ i, m ≤ frequency (A.F i)) :
    edge A + 4*m / Back.period ≤ eigenvalue A w := by
  rw [edge,eigenvalue,←add_div]
  apply div_le_div_of_nonneg_right _ positive_period.le
  apply add_le_add_left
  refine le_trans ?_ (particles_lower w m hmin)
  have he : (2:ℝ) ≤ particles w.val := by exact_mod_cast two_particles hne
  nlinarith

theorem strict_ground {w : Balanced} (hne : w ≠ empty) : edge A < eigenvalue A w := by
  obtain ⟨δ,hδ,e⟩ := h.gap
  exact lt_of_lt_of_le (lt_add_of_pos_right _
    (div_pos (by positivity) positive_period)) (above_ground hne δ hδ.le e)

theorem simple (x : fixed) :
    (x,(edge A:ℂ) • x) ∈ A.metricMean.graph ↔ ∃ c : ℂ, x = c • h.ground := by
  classical
  constructor
  · intro he
    refine ⟨⟪h.eigenbasis empty,x⟫_ℂ,Coordinates.ext h.eigenbasis fun w => ?_⟩
    rw [←h.empty_ground,inner_smul_right,orthonormal_iff_ite.mp h.eigenbasis.orthonormal]
    by_cases hw : w = empty
    · rw [if_pos hw,mul_one,hw]
    · rw [if_neg hw,mul_zero]
      have e := (h.metric_coefficients _ _).mp he w
      rw [inner_smul_right] at e
      exact (mul_eq_mul_right_iff.mp e).resolve_left
        (Complex.ofReal_injective.ne (h.strict_ground hw).ne)
  · rintro ⟨c,rfl⟩
    rw [smul_comm (edge A:ℂ)]
    exact A.metricMean.graph.smul_mem c h.ground_graph

end Strict
variable {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hat : a < t)
include hat

theorem frequency_min : ∃ j : ℕ, ∀ i,
    frequency ((accumulated hs ha ht).F j) ≤ frequency ((accumulated hs ha ht).F i) := by
  let f := fun i => frequency ((accumulated hs ha ht).F i)
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * f 0 / (t-a))
  have h0 : 0 ∈ Finset.range (N+1) := by simp
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image _ f ⟨0,h0⟩
  refine ⟨j,fun i => ?_⟩
  by_cases hi : i < N+1
  · exact hj i (Finset.mem_range.mpr hi)
  refine le_trans (hj 0 h0) ?_
  rw [div_lt_iff₀ (sub_pos.mpr hat)] at hN
  have hni : (N:ℝ) ≤ freq i := by
    unfold freq
    exact_mod_cast (show N ≤ i+1 by omega)
  refine le_trans ?_ (integrated_frequency (freq_pos i) hs ha hat)
  nlinarith [mul_le_mul_of_nonneg_left hni (sub_pos.mpr hat).le]

theorem exact_gap :
    let A := accumulated hs ha ht
    ∃ j : ℕ, (∀ i, frequency (A.F j) ≤ frequency (A.F i)) ∧
      2*(t-a) / Back.period ≤ 4*frequency (A.F j) / Back.period ∧
      eigenvalue A (pairAt j) = edge A + 4*frequency (A.F j) / Back.period ∧
      (∀ w : Balanced, w ≠ empty → eigenvalue A (pairAt j) ≤ eigenvalue A w) := by
  let A := accumulated hs ha ht
  obtain ⟨j,hj⟩ := frequency_min hs ha ht hat
  have h := strict hs ha ht hat
  refine ⟨j,hj,?_,pair_energy A j,fun w hw => ?_⟩
  · apply div_le_div_of_nonneg_right _ positive_period.le
    have he : (t-a)*(freq j/2) ≤ frequency (A.F j) :=
      integrated_frequency (freq_pos j) hs ha hat
    nlinarith [mul_le_mul_of_nonneg_left (freq_ge j) (sub_pos.mpr hat).le]
  · rw [pair_energy]
    exact Strict.above_ground hw _ (h.pos_freq j).le hj

#print axioms Occupation.two_particles
#print axioms Strict.simple
#print axioms exact_gap
end ADM.Gowdy.Operator.Spectrum
