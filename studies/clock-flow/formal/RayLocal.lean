import ClockFlow.RaySeparation

/-! A finite list cannot improve infinitesimal conditioning by
permuting its members. No continuity of a labelling is assumed. -/
noncomputable section
namespace ClockFlow.PhaseOrbit
open Static Finset Real Filter Topology
variable {I A B S : Type*} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B] [Finite S]

omit [DecidableEq I] in
theorem gapSq_pos {P Q : Panel I} (h : P ≠ Q) : 0 < gapSq P Q := by
  obtain ⟨u,v,n⟩ : ∃ u v, P u v ≠ Q u v := by
    by_contra! w
    exact h (funext fun a => funext (w a))
  unfold gapSq
  apply div_pos _ (by norm_num)
  apply sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨u,mem_univ _,sum_pos' (fun _ _ => sq_nonneg _) ⟨v,mem_univ _,
    pow_pos (norm_sub_pos_iff.mpr n) 2⟩⟩

omit [Fintype I] in
theorem trivial_turn (P : Panel I) (i : I) : turn P (ray i 0) = P := by
  have h : ray i 0 = (fun _ => 0) := by funext j; simp [ray]
  funext u v
  simp [h,turn,phase,weight]

def chord (t : ℝ) := ‖phase t - phase 0‖^2

theorem small_pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < chord t := by
  have a : ∀ᶠ t in 𝓝[>] (0:ℝ), t < π :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds pi_pos)
  filter_upwards [a,self_mem_nhdsWithin] with t b p
  apply pow_pos
  rw [norm_sub_pos_iff]
  intro h
  have e := congrArg Complex.im h
  rw [phase,phase,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im,sin_zero] at e
  exact (sin_pos_of_pos_of_lt_pi p b).ne e.symm

theorem finite_local (P : Panel I) (R : S → Panel I) (i : I) (c : ℝ)
    (cover : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ s, gapSq (turn P (ray i t)) (R s) ≤ c*chord t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), gapSq (turn P (ray i t)) P ≤ c*chord t := by
  have w : ∀ᶠ t in 𝓝 (0:ℝ), ∀ s, gapSq (turn P (ray i t)) (R s) ≤ c*chord t → R s = P := by
    rw [eventually_all]
    intro s
    by_cases e : R s = P
    · exact Eventually.of_forall fun _ _ => e
    let f (t : ℝ) := gapSq (turn P (ray i t)) (R s) - c*chord t
    have pos : 0 < f 0 := by simpa [f,trivial_turn,chord] using gapSq_pos (Ne.symm e)
    have k : Continuous f := by
      have h (j : I) : Continuous (fun t => ray i t j) := by
        unfold ray
        by_cases x : i=j <;> simp [x] <;> fun_prop
      unfold f gapSq turn weight chord phase
      fun_prop
    filter_upwards [k.continuousAt.eventually (eventually_gt_nhds pos)] with t ht
    intro un
    exact ((sub_pos.mp ht).not_ge un).elim
  filter_upwards [cover,eventually_nhdsWithin_of_eventually_nhds w] with t h q
  obtain ⟨s,k⟩ := h
  exact q s k ▸ k

variable (T : Basis I A B)

theorem local_lower (a : 2 ≤ Fintype.card A) (b : 2 ≤ Fintype.card B) (R : S → Panel I)
    (i : I) (c : ℝ)
    (cover : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ s, gapSq (turn T.panel (ray i t)) (R s) ≤ c*chord t) :
    coeff T i ≤ c := by
  obtain ⟨t,h,p⟩ := ((finite_local T.panel R i c cover).and small_pos).exists
  have w := separation T a b i t 0
  rw [trivial_turn] at w
  exact le_of_mul_le_mul_right (w.trans h) p

end ClockFlow.PhaseOrbit
