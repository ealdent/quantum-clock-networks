import SliceWeylExchangePulse

/-! # Detecting the core commutator with bounded pulses -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse
open scoped InnerProductSpace ComplexConjugate Topology
open Filter Set
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 1000000

variable {a b : Mode → ℂ} {d : ℂ}
  (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0)
  (hb : Summable (fun k => ‖b k‖^2)) (g0 : ∀ i, b (0,i) = 0)


theorem exchange_near (hc : radiation a ha h0 * radiation b hb g0 - radiation b hb g0 * radiation a ha h0 =
      d • (1 : Module.End ℂ Core)) (hd : d ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ¬ Commute (U a ha h0 r) (U b hb g0 t) := by
  filter_upwards [Exchange.phase_near hd hr] with t ht
  exact fun e => ht ((exchange_iff ha h0 hb g0 hc r t).mp e)

/-- With the first pulse fixed, one explicit second amplitude realizes
the largest possible commutator norm of two unitaries. -/
theorem exchange_saturates (hc : radiation a ha h0 * radiation b hb g0 - radiation b hb g0 * radiation a ha h0 =
      d • (1 : Module.End ℂ Core)) (hd : d ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    let t := -Real.pi / (r * d.im)
    U a ha h0 r * U b hb g0 t = -(U b hb g0 t * U a ha h0 r) ∧
      ‖U a ha h0 r * U b hb g0 t - U b hb g0 t * U a ha h0 r‖ = 2 := by
  have hp := Exchange.phase_minus_one hd (Exchange.scalar_re ha h0 hb g0 hc) hr
  dsimp only
  constructor
  · rw [exchange ha h0 hb g0 hc,hp]
    refine ContinuousLinearMap.ext fun x => ?_
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,neg_smul,one_smul]
  · rw [exchange_norm ha h0 hb g0 hc,hp,show (-1:ℂ) - 1 = -(2:ℂ) by norm_num,norm_neg]
    norm_num

theorem exchange_of_commute
    (hc : Commute (radiation a ha h0) (radiation b hb g0)) (r t : ℝ) :
    Commute (U a ha h0 r) (U b hb g0 t) := by
  have hd := radiation_comm ha hb h0 g0 ((radiation_commute_iff ha hb h0 g0).mp hc)
  rw [exchange_iff ha h0 hb g0 hd]
  simp

/-- There is no phase ambiguity if the second amplitude can be taken
arbitrarily small and nonzero. -/
theorem exchange_frequent_iff {r : ℝ} (hr : r ≠ 0) :
    (∃ᶠ t : ℝ in 𝓝[≠] 0, Commute (U a ha h0 r) (U b hb g0 t)) ↔
      Commute (radiation a ha h0) (radiation b hb g0) := by
  constructor
  · intro h
    have hs := skew_sum ha hb
    have hd := radiation_comm ha hb h0 g0 hs
    by_cases he : (∑' k, conj (a k)*b k) - conj (∑' k, conj (a k)*b k) = 0
    · rw [he] at hs
      exact (radiation_commute_iff ha hb h0 g0).mpr hs
    · exact (h (exchange_near ha h0 hb g0 hd he hr)).elim
  · intro hc
    exact (Eventually.of_forall (exchange_of_commute ha h0 hb g0 hc r)).frequently

theorem exchange_all_iff :
    (∀ r t : ℝ, Commute (U a ha h0 r) (U b hb g0 t)) ↔
      (∑' k, conj (a k)*b k).im = 0 := by
  rw [← radiation_commute_iff_real ha hb h0 g0]
  constructor
  · intro h
    apply (exchange_frequent_iff ha h0 hb g0 one_ne_zero).mp
    exact (Eventually.of_forall (h 1)).frequently
  · exact exchange_of_commute ha h0 hb g0

#print axioms exchange_near
#print axioms exchange_saturates
#print axioms exchange_frequent_iff
#print axioms exchange_all_iff
end ADM.Slice.Tidal.Fock.Pulse
