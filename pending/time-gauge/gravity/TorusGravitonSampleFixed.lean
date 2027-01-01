import TorusGravitonSample

/-! # A single fixed decoder that needs no prior clock window -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000
open AntiWick.Infinite (neutral End)
namespace Sample
variable {K : AntiWick.Infinite.End} {x : Hilbert} {n : ℕ} {T t ε y : ℝ}

variable {A : ℝ → End} {ψ : ℝ → ℝ → Hilbert} {N : ℝ → ℕ} {δ r : ℝ}
open Finset

/-- Inverse on the open signal range. Saturated endpoints report zero.
Only the finitely many values on the resolution grid are used. -/
def fixedDecode (y : ℝ) : ℝ := by
  classical
  exact if y ∈ Set.range signal then Function.invFun signal y else 0

@[simp] theorem fixedDecode_signal (t : ℝ) : fixedDecode (signal t) = t := by
  rw [fixedDecode,if_pos (Set.mem_range_self _),Function.leftInverse_invFun signal_anti.injective]

theorem fixedDecode_bad (ht : |t| ≤ T) (hy : ε ≤ |fixedDecode y - t|) :
    min ε 1 ≤ |decode (T+1) y - t| := by
  have hT : 0 ≤ T+1 := by linarith [abs_nonneg t]
  have hs := (decode_spec hT y).2
  unfold clampSignal at hs
  have ho : signal (T+1) ≤ signal (-(T+1)) := signal_anti.antitone (by linarith)
  rcases le_total y (signal (T+1)) with h|h
  · rw [min_eq_left (h.trans ho),max_eq_left h] at hs
    rw [signal_anti.injective hs]
    exact (min_le_right _ _).trans ((show 1 ≤ T+1-t by linarith [(abs_le.mp ht).2]).trans
      (le_abs_self _))
  rcases le_total y (signal (-(T+1))) with h'|h'
  · rw [min_eq_left h',max_eq_right h] at hs
    rw [← hs,fixedDecode_signal] at hy
    exact (min_le_left _ _).trans hy
  rw [min_eq_right h',max_eq_right ho] at hs
  rw [signal_anti.injective hs]
  exact (min_le_right _ _).trans ((show 1 ≤ -(-(T+1)-t) by linarith [(abs_le.mp ht).1]).trans
    (neg_le_abs _))

def fixedBad (n : ℕ) (t ε : ℝ) : Finset (Fin (n+1)) :=
  univ.filter (fun k => ε ≤ |fixedDecode (raw n k) - t|)

def fixedFailure (K : End) (n : ℕ) (x : Hilbert) (t ε : ℝ) :=
  ev x (event K n (fixedBad n t ε))

theorem fixed_bound (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hn : 0 < n) (hx : ‖x‖ = 1)
    (ht : |t| ≤ T) (hε : 0 < ε) :
    (min ε 1)^2 * fixedFailure K n x t ε ≤ Real.cosh (T+1) ^ 4 *
      (‖K x - (signal t:ℂ) • x‖^2 + 1/(n:ℝ)) := by
  have hsub : fixedBad n t ε ⊆ bad (T+1) n t (min ε 1) := by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,fixedDecode_bad ht (mem_filter.mp hk).2⟩
  have ht' : |t| ≤ T+1 := by linarith
  refine le_trans ?_ (failure_bound ha hc hn hx ht' (lt_min hε zero_lt_one))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [failure,fixedFailure,event_born,event_born]
  exact sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => prob_nonneg ha hc n x k

theorem Prepared.fixed (p : Prepared T A ψ) (hN : Tendsto N (𝓝[>] (0:ℝ)) atTop)
    (hε : 0 < ε) :
    TendstoUniformlyOn (fun h t => fixedFailure (A h) (N h) (ψ h t) t ε)
      (fun _ => 0) (𝓝[>] (0:ℝ)) (Set.Icc (-T) T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  have he := sq_pos_of_pos (lt_min hε zero_lt_one)
  have hp := pow_pos (Real.cosh_pos (T+1)) 4
  let a := (min ε 1)^2 * δ / (Real.cosh (T+1) ^ 4) / 2
  have ha : 0 < a := div_pos (div_pos (mul_pos he hδ) hp) (by norm_num)
  have hlim := tendsto_one_div_atTop_nhds_zero_nat.comp hN
  filter_upwards [self_mem_nhdsWithin,hN.eventually (eventually_gt_atTop 0),
    hlim.eventually (gt_mem_nhds ha),p.accurate _ (Real.sqrt_pos.mpr ha)]
    with h hh hn hb hr t ht
  have h0 : 0 ≤ fixedFailure (A h) (N h) (ψ h t) t ε :=
    (event_range (p.selfadjoint h hh) (p.contraction h hh) _ _ _).1
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg h0]
  apply (mul_lt_mul_iff_right₀ he).mp
  have ht' := abs_le.mpr ht
  refine (fixed_bound (p.selfadjoint h hh) (p.contraction h hh) hn
    (p.unit h hh t ht') ht' hε).trans_lt ?_
  have hsm := pow_lt_pow_left₀ (hr t ht') (norm_nonneg _) (show 2 ≠ (0:ℕ) by decide)
  rw [Real.sq_sqrt ha.le] at hsm
  rw [← lt_div_iff₀' hp]
  exact (add_lt_add hsm hb).trans_eq (add_halves _)

#print axioms fixedDecode_signal
#print axioms fixed_bound
#print axioms Prepared.fixed

/-- Any fixed output alphabet misses a whole tolerance ball at some time,
even if a different deterministic decoder is chosen for each h. -/
theorem missed (D : Fin n → ℝ) (hε : 0 < ε) (hn : (n:ℝ) * ε ≤ T) :
    ∃ t : ℝ, |t| ≤ T ∧ ∀ i, ε ≤ |D i - t| := by
  let grid (i : Fin (n+1)) := 2 * (i.val:ℝ) * ε - T
  have hw (i : Fin (n+1)) : |grid i| ≤ T := by
    have hi : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    unfold grid
    rw [abs_le]
    constructor
    · linarith [show 0 ≤ 2 * (i.val:ℝ) * ε by positivity]
    linarith [mul_le_mul_of_nonneg_right hi hε.le]
  by_contra! h
  choose f hf using fun i => h (grid i) (hw i)
  have he (i j : Fin (n+1)) (hij : i < j) (heq : f i = f j) : False := by
    have hg : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast show i.val + 1 ≤ j.val from hij
    have hi := (abs_lt.mp (hf i)).2
    have hj := (abs_lt.mp (hf j)).1
    rw [heq] at hi
    unfold grid at hi hj
    linarith [mul_le_mul_of_nonneg_right hg hε.le]
  obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  exact (lt_or_gt_of_ne hij).elim (fun h => he i j h e) (fun h => he j i h e.symm)

theorem certain_failure (D : Fin n → ℝ) {E : Fin n → End} (hp : IsPOVM E)
    (v : ℝ → Hilbert) (hv : ∀ t : ℝ, |t| ≤ T → ‖v t‖ = 1)
    (hε : 0 < ε) (hn : (n:ℝ)*ε ≤ T) :
    ∃ t : ℝ, |t| ≤ T ∧
      ∑ i ∈ univ.filter (fun i => ε ≤ |D i - t|), ev (v t) (E i) = 1 := by
  obtain ⟨t,ht,he⟩ := missed D hε hn
  refine ⟨t,ht,?_⟩
  rw [filter_true_of_mem (fun i _ => he i),← map_sum,hp.total,ev_one,hv t ht,one_pow]

#print axioms certain_failure

end Sample
end ADM.Quantum.Osgood.Pair
