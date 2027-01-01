import LieCompressApprox

/-! # The bracket data impose no restriction on the limiting unitary groups -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open scoped InnerProductSpace Matrix.Norms.L2Operator Topology
open Filter
open ContinuousLinearMap (adjoint adjoint_inner_right adjoint_inner_left)
open NormedSpace (exp)

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {I : Type} [Fintype I] [DecidableEq I] {ι : Type}


/-- Strong convergence, locally uniform in time. -/
def Approximates (U : ℝ → Op X) (V : ℕ → ℝ → Op X) : Prop :=
  ∀ x : X, ∀ T : ℝ, ∀ δ > (0:ℝ), ∀ᶠ n in atTop,
    ∀ t : ℝ, |t| ≤ T → ‖V n t x - U t x‖ < δ

theorem basis_approx (b : HilbertBasis ℕ ℂ X) {U : ℝ → Op X} {V : ℕ → ℝ → Op X}
    (hU : ∀ t, U t ∈ unitary (Op X)) (hV : ∀ n t, V n t ∈ unitary (Op X))
    (h : ∀ j : ℕ, ∀ T : ℝ, ∀ δ > (0:ℝ), ∀ᶠ n in atTop,
      ∀ t : ℝ, |t| ≤ T → ‖V n t (b j) - U t (b j)‖ < δ) :
    Approximates U V := by
  intro x T δ hδ
  let S := Submodule.span ℂ (Set.range b)
  let P := fun y : X => ∀ r > (0:ℝ), ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ T →
    ‖V n t y-U t y‖ < r
  have hP (y : X) (hy : y ∈ S) : P y := by
    refine Submodule.span_induction (p:=fun y _ => P y) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j,rfl⟩
      exact h j T
    · intro r hr
      exact Eventually.of_forall fun _ _ _ => by simpa using hr
    · intro u v _ _ hu hv r hr
      filter_upwards [hu (r/2) (by positivity),hv (r/2) (by positivity)] with n hn hm t ht
      rw [map_add,map_add,add_sub_add_comm]
      exact (norm_add_le _ _).trans_lt ((add_lt_add (hn t ht) (hm t ht)).trans_eq
        (add_halves r))
    intro a y _ hy r hr
    let d := r/(‖a‖+1)
    have hd : 0 < d := by unfold d; positivity
    have he : (‖a‖+1)*d = r := mul_div_cancel₀ _ (by positivity)
    filter_upwards [hy d hd] with n hn t ht
    rw [map_smul,map_smul,← smul_sub,norm_smul]
    exact (mul_le_mul_of_nonneg_left (hn t ht).le (norm_nonneg a)).trans_lt
      (by linarith only [he,hd])
  have hdense : Dense (S : Set X) := Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (hdense x) (δ/4) (by positivity)
  rw [dist_eq_norm] at hxy
  filter_upwards [hP y hy (δ/2) (by positivity)] with n hn t ht
  have ha : ‖V n t x - V n t y‖ < δ/4 := by rw [← map_sub,unitary_norm (hV n t)]; exact hxy
  have hb : ‖U t y - U t x‖ < δ/4 := by rw [norm_sub_rev,← map_sub,unitary_norm (hU t)]; exact hxy
  linarith only [ha,hb,hn t ht,norm_sub_le_norm_sub_add_norm_sub (V n t x) (V n t y) (U t x),
    norm_sub_le_norm_sub_add_norm_sub (V n t y) (U t y) (U t x)]

variable {U : ι → ℝ → Op X} {T : Bracket ι → Mat ℕ}

theorem group_sections [Countable ι] (b : HilbertBasis ℕ ℂ X) (hU : ∀ i, UnitaryGroup (U i)) :
    ∃ B : ∀ n, ι → Mat (Fin n), (∀ n i, (B n i).IsHermitian) ∧
      ∀ i, Approximates (U i) (fun n => evolve (baseline b (B n) i)) := by
  obtain ⟨f,hf⟩ := exists_injective_nat ι
  let S := fun k : ℕ => {i | f i < k}
  have hs (k : ℕ) : (S k).Finite := (Set.finite_Iio k).preimage hf.injOn
  let e := fun k : ℕ => ((k:ℝ)+2)⁻¹
  have he (k) : 0 < e k := by unfold e; positivity
  have hlim : Tendsto e atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n : ℕ => show (n:ℝ) ≤ (n:ℝ)+2 by linarith) tendsto_natCast_atTop_atTop)
  obtain ⟨k,hk,hk'⟩ := slow_cutoff (fun m => joint_sections b hU (hs m) m (he m))
    (fun n => ⟨0,fun _ _ j hj => False.elim (Nat.not_lt_zero j hj)⟩)
  choose s h using hk'
  let B := fun n i => finitePart b n (secant (U i) (s n))
  have hb (n i) : (B n i).IsHermitian := finitePart_hermitian b n ((hU i).secant_self _)
  refine ⟨B,hb,fun i => basis_approx b (hU i).unit (fun n =>
    evolve_unitary (place_hermitian b _ (hb n i))) ?_⟩
  intro j L δ hδ
  filter_upwards [hk.eventually (eventually_gt_atTop (f i)),hk.eventually (eventually_gt_atTop j),
    (tendsto_natCast_atTop_atTop.comp hk).eventually (eventually_ge_atTop L),
    (hlim.comp hk).eventually (gt_mem_nhds hδ)] with n hi hj hL hd t ht
  exact (h n i hi j hj t (ht.trans hL)).trans hd

def targetPulses (U : ι → ℝ → Op X) : List (ι × ℝ) → Op X
  | [] => 1
  | (i,t) :: a => U i t * targetPulses U a

theorem pulse_limit {R : ℕ → ι → Op X} (hR : ∀ n i, IsSelfAdjoint (R n i))
    (h : ∀ i, Approximates (U i) (fun n => evolve (R n i))) (a : List (ι × ℝ)) (x : X) :
    Tendsto (fun n => pulses (R n) a x) atTop (𝓝 (targetPulses U a x)) := by
  induction a with
  | nil => exact tendsto_const_nhds
  | cons z a ih =>
    rcases z with ⟨i,t⟩
    simp only [pulses,targetPulses,ContinuousLinearMap.mul_apply]
    apply varying (C:=1) _ _ ih
    · intro n y
      rw [unitary_norm (evolve_unitary (hR n i) t),one_mul]
    intro y
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [h i y |t| δ hδ] with n hn
    rw [dist_eq_norm]
    exact hn t le_rfl

/-- Independently choose any formally compatible bracket entries and any
strongly continuous unitary group for each generator. Even if there are
unbounded limit generators, a single sequence of finite matrices realizes
both prescriptions in their respective topologies. -/
theorem arbitrary_groups [Countable ι] (b : HilbertBasis ℕ ℂ X)
    (hT : Compatible Set.univ T) (hU : ∀ i, UnitaryGroup (U i)) :
    ∃ (B : ∀ n, ι → Mat (Fin n)) (R : ℕ → ι → Op X),
      (∀ n i, (B n i).IsHermitian) ∧
      Matches b T (fun n => baseline b (B n)) R ∧
      (∀ i, Approximates (U i) (fun n => evolve (R n i))) ∧
      ∀ a : List (ι × ℝ), ∀ x, Tendsto (fun n => pulses (R n) a x)
        atTop (𝓝 (targetPulses U a x)) := by
  obtain ⟨B,hb,h⟩ := group_sections b hU
  obtain ⟨R,hr⟩ := diagonal b hT B hb
  have hp (i) : Approximates (U i) (fun n => evolve (R n i)) := by
    intro x L δ hδ
    filter_upwards [h i x L (δ/2) (by positivity),hr.uniform x (δ/2) (by positivity)]
      with n hn hm t ht
    have hu : ‖evolve (R n i) t x - evolve (baseline b (B n) i) t x‖ < δ/2 := by
      simpa only [pulses,mul_one] using hm [(i,t)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (evolve (baseline b (B n) i) t x) _).trans_lt
      ((add_lt_add hu (hn t ht)).trans_eq (add_halves δ))
  exact ⟨B,R,hb,hr,hp,pulse_limit hr.hermitian hp⟩

#print axioms Approximates
#print axioms basis_approx
#print axioms group_sections
#print axioms targetPulses
#print axioms pulse_limit
#print axioms arbitrary_groups
end ADM.Quantum.LieCompress
