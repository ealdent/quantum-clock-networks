import SliceWeylFock

/-! # Finite low-energy windows for the radiative two-polarization Fock space -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Low
open WaveSharp
open Scalar (omega)
open Filter
open scoped InnerProductSpace Topology

def allowed (B : ℝ) : Set Occ := {μ | ¬ HasZero μ ∧ total μ ≤ B}

/-- The cube bound concerns the decoded momentum, never the enumeration of modes. -/
private theorem finite_modes (n : ℕ) :
    {k : Momentum | omega (code.symm k).1 ≤ n}.Finite := by
  let C : Set Momentum := {u | ∀ i, u i ∈ Set.Icc (-(n : ℤ)) (n : ℤ)}
  have hC : C.Finite := Set.Finite.pi' (t := fun _ : Fin 3 => Set.Icc (-(n : ℤ)) (n : ℤ))
    (fun _ => Set.finite_Icc _ _)
  refine ((hC.prod (Set.finite_univ : (Set.univ : Set (Fin 2)).Finite)).image code).subset ?_
  intro k hk
  refine ⟨code.symm k, ⟨?_, Set.mem_univ _⟩, code.apply_symm_apply k⟩
  have h (i : Fin 3) : |(code.symm k).1 i| ≤ (n : ℤ) := by
    have hle : |((code.symm k).1 i : ℝ)| ≤ omega (code.symm k).1 := by
      rw [← Real.sqrt_sq_eq_abs, Scalar.omega]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum
        (f := fun j => ((code.symm k).1 j : ℝ)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact_mod_cast hle.trans hk
  exact fun i => abs_le.mp (h i)

private theorem finite_nat (n : ℕ) : (allowed n).Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton (0 : Occ)).subset ?_
    intro μ h
    show μ = 0
    by_contra hμ
    have he := total_ge h.1 hμ
    have hu : total μ ≤ ((0:ℕ) : ℝ) := h.2
    norm_num at hu
    linarith
  | succ n ih =>
    refine ((Set.finite_singleton (0 : Occ)).union
      (((finite_modes (n+1)).prod ih).image (fun p => p.1 ::ₘ p.2))).subset ?_
    intro μ
    induction μ using Multiset.induction_on with
    | empty => exact fun _ => Or.inl rfl
    | cons k μ _ =>
      rintro ⟨hz,ht⟩
      have hzero : ¬ HasZero μ := by
        rintro ⟨j,hj,he⟩
        exact hz ⟨j,Multiset.mem_cons_of_mem hj,he⟩
      have hs : ¬ HasZero (k ::ₘ (0 : Occ)) := by
        rintro ⟨j,hj,he⟩
        exact hz ⟨j,Multiset.mem_cons.mpr (Or.inl (by simpa using hj)),he⟩
      have hlo := total_ge hs (by simp)
      rw [total_cons,show total 0 = 0 by simp [total], add_zero] at hlo
      rw [total_cons] at ht
      refine Or.inr ⟨(k,μ),⟨?_,⟨hzero,?_⟩⟩,rfl⟩
      · exact (le_add_of_nonneg_right (total_nonneg μ)).trans ht
      · rw [Nat.cast_succ] at ht
        change total μ ≤ (n : ℝ)
        linarith only [ht,hlo]

/-- Every radiative energy window has finite support, without any condition on charge. -/
theorem finite (B : ℝ) : (allowed B).Finite :=
  (finite_nat ⌈B⌉₊).subset fun _ h => ⟨h.1, h.2.trans (Nat.le_ceil B)⟩

def weight (B : ℝ) (v : Space) : ℝ :=
  ∑ μ ∈ (finite B).toFinset, ‖incl v μ‖^2

/-- Markov's bound, without normalization or a restriction on the cutoff. -/
theorem energy_tail (v : ↥(GroupLaw.domain flow)) (B : ℝ) :
    max B 0 * (‖v.val‖^2 - weight B v.val) ≤ (⟪v.val,GroupLaw.energy flow v⟫_ℂ).re := by
  classical
  let S := (finite B).toFinset
  let p (μ : Occ) := ‖incl v.val μ‖^2
  have hall : HasSum p (‖v.val‖^2) := by
    simpa only [incl.norm_map] using Particles.mass_sum (incl v.val)
  have hlow : HasSum (fun μ => if μ ∈ S then p μ else 0) (weight B v.val) := by
    have h : weight B v.val = ∑ μ ∈ S, if μ ∈ S then p μ else 0 :=
      Finset.sum_congr rfl fun μ hμ => (if_pos hμ).symm
    rw [h]
    exact hasSum_sum_of_ne_finset_zero fun _ hμ => if_neg hμ
  refine hasSum_le (fun μ => ?_) ((hall.sub hlow).mul_left (max B 0)) (flow_energy_sum v)
  change max B 0 * (p μ - if μ ∈ S then p μ else 0) ≤ total μ * p μ
  by_cases hm : μ ∈ S
  · rw [if_pos hm,sub_self,mul_zero]
    exact mul_nonneg (total_nonneg μ) (sq_nonneg _)
  rw [if_neg hm,sub_zero]
  by_cases hz : HasZero μ
  · have hp : p μ = 0 := by
      unfold p
      rw [show incl v.val μ = 0 from v.val.property μ hz]
      simp
    rw [hp,mul_zero,mul_zero]
  have he : B < total μ := lt_of_not_ge fun h =>
    hm ((finite B).mem_toFinset.mpr ⟨hz,h⟩)
  exact mul_le_mul_of_nonneg_right (max_le he.le (total_nonneg μ)) (sq_nonneg _)

theorem energy_lower {v : ↥(GroupLaw.domain flow)} (hv : ‖v.val‖ = 1) {B : ℝ}
    (hb : 0 ≤ B) : B * (1 - weight B v.val) ≤ (⟪v.val,GroupLaw.energy flow v⟫_ℂ).re := by
  simpa only [max_eq_left hb,hv,one_pow] using energy_tail v B

variable {ι : Type*} {l : Filter ι}

/-- Only pointwise decay of the individual radiative coefficients is needed. -/
theorem weight_tendsto_zero {x : ι → Space} (B : ℝ)
    (hn : ∀ μ : Occ, ¬ HasZero μ → Tendsto (fun i => ‖incl (x i) μ‖) l (𝓝 0)) :
    Tendsto (fun i => weight B (x i)) l (𝓝 0) := by
  have hz (μ : Occ) (hμ : μ ∈ (finite B).toFinset) :
      Tendsto (fun i => ‖incl (x i) μ‖^2) l (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using
      (hn μ ((finite B).mem_toFinset.mp hμ).1).pow 2
  simpa only [weight,Finset.sum_const_zero] using tendsto_finset_sum _ hz

/-- Escape of every fixed occupation forces the mean energy to diverge. -/
theorem energy_tendsto_atTop {v : ι → ↥(GroupLaw.domain flow)}
    (hv : ∀ᶠ i in l, ‖(v i).val‖ = 1)
    (hn : ∀ μ : Occ, ¬ HasZero μ → Tendsto (fun i => ‖incl (v i).val μ‖) l (𝓝 0)) :
    Tendsto (fun i => (⟪(v i).val,GroupLaw.energy flow (v i)⟫_ℂ).re) l atTop := by
  apply tendsto_atTop.2
  intro R
  let B := 2 * |R|
  have hb : 0 ≤ B := by unfold B; positivity
  have hw := weight_tendsto_zero (x := fun i => (v i).val) B hn
  filter_upwards [hv,hw.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
    with i hi hlo
  apply le_trans _ (energy_lower hi hb)
  have hh : (1:ℝ)/2 ≤ 1 - weight B (v i).val := by
    linarith only [show weight B (v i).val < 1/2 from hlo]
  exact (le_abs_self R).trans ((le_of_eq (show |R| = B * (1/2) by unfold B; ring)).trans
    (mul_le_mul_of_nonneg_left hh hb))

#print axioms finite
#print axioms energy_tail
#print axioms energy_lower
#print axioms weight_tendsto_zero
#print axioms energy_tendsto_atTop
end ADM.Slice.Tidal.Fock.Low
