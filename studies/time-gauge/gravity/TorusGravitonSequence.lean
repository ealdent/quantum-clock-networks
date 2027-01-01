import TorusGravitonSequenceSchedule

/-! # A repeatable graviton clock from one preparation

The windows and probe count are calibrated. Both endpoint times and the
signed advance between them can be unknown. No intermediate vector is
assumed to be an approximate eigenvector. -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Sequence
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End)
open Sample (Hilbert signal)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {v w x y : Hilbert} {M : End}
  {a b d δ ε t s h T : ℝ} {n : ℕ}

variable {K : ℝ → End} {U : ℝ → ℝ → Motion}


/-- Uniform control of repeated probes. The last two fields use the
actual sequential Born law in the final physical frame. -/
structure Repeated (T : ℝ) (M : End) (V : ℝ → Motion) (x : Hilbert)
    (n : ℕ) (ε δ : ℝ) : Prop where
  count : 0 < n
  any : ∀ m ≤ 2*n, ∀ ts : Fin m → ℝ, (∀ i, |ts i| ≤ T) → Gentle (run M V ts) x δ
  epochs : ∀ s t : ℝ, |s| ≤ T → |t| ≤ T → Gentle (pair M V n s t) x δ
  error : ∀ s t : ℝ, |s| ≤ T → |t| ≤ T →
    ∑ b ∈ bad T n s t ε, ‖outgoing M V s t x b‖^2 < δ
  sign : ∀ s t : ℝ, |s| ≤ T → |t| ≤ T → ε ≤ |t-s| →
    ∑ b ∈ wrong T n s t, ‖outgoing M V s t x b‖^2 < δ

theorem Covers.repeated {V : ℝ → Motion} (p : Covers T M V x n d)
    (hn : 0 < n) (hx : ‖x‖ = 1) (he : 0 < ε) (hd : 0 ≤ d)
    (hb : 2*d + price T ε / n < δ) : Repeated T M V x n ε δ := by
  have hc : 2*d ≤ δ :=
    (le_add_of_nonneg_right (by unfold price; positivity)).trans hb.le
  have hh (s t : ℝ) (hs : |s| ≤ T) (ht : |t| ≤ T) :=
    lt_of_le_of_lt (failure hn hs ht he hx hd (p.epochs s t hs ht)) hb
  refine ⟨hn,fun m hm ts ht => (p.script m hm ts ht).gentle hd hx hc,
    fun s t hs ht => (p.epochs s t hs ht).gentle hd hx hc,hh,?_⟩
  intro s t hs ht hl
  exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (wrong_subset hl)
    (fun _ _ _ => sq_nonneg _)) (hh s t hs ht)

/-- A finite calibration. Any positive shot count exceeding
2·price/δ works for all sufficiently small h for each fixed preparation. -/
theorem Tracks.at_count (p : Tracks T K U) (he : 0 < ε) (hd : 0 < δ)
    (hn : 0 < n) (hc : price T ε / n < δ/2) (hx : ‖x‖ = 1) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Repeated T (K h) (U h) x n ε δ := by
  have hm : 0 < δ/4 := by positivity
  filter_upwards [p.covers hx n hm] with h hh
  exact hh.repeated hn hx he hm.le (by linarith)

theorem Tracks.calibrated (p : Tracks T K U) (he : 0 < ε) (hd : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : Hilbert, ‖x‖ = 1 →
      ∀ᶠ h in 𝓝[>] (0:ℝ), Repeated T (K h) (U h) x n ε δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (price T ε / (δ/2))
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by unfold price; positivity) hn
  have hn'' : 0 < n := by exact_mod_cast hn'
  have hc : price T ε / n < δ/2 := by
    rw [div_lt_iff₀ hn',mul_comm]
    exact (div_lt_iff₀ (half_pos hd)).mp hn
  exact ⟨n,hn'',fun _ hx => p.at_count he hd hn'' hc hx⟩

/-- One schedule selected without reference to the state or the desired
accuracy. Uniformity is over the signed times, pointwise in the state. -/
theorem Schedule.repeatable {N : ℝ → ℕ} (p : Schedule T K U N)
    (hx : ‖x‖ = 1) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Repeated T (K h) (U h) x (N h) ε δ := by
  have hm : 0 < δ/4 := by positivity
  have hl := (tendsto_one_div_atTop_nhds_zero_nat.comp p.grows).const_mul (price T ε)
  rw [mul_zero] at hl
  filter_upwards [p.uniform x hx _ hm,p.grows.eventually (eventually_gt_atTop 0),
    hl.eventually (gt_mem_nhds (half_pos hd))] with h hh hn hb
  change price T ε * (1/(N h:ℝ)) < δ/2 at hb
  rw [← mul_div_assoc,mul_one] at hb
  exact hh.repeated hn hx he hm.le (by linarith)

theorem Tracks.repeatable (p : Tracks T K U) :
    ∃ N : ℝ → ℕ, Tendsto N (𝓝[>] (0:ℝ)) atTop ∧
      ∀ x : Hilbert, ‖x‖ = 1 → ∀ ε δ : ℝ, 0 < ε → 0 < δ →
        ∀ᶠ h in 𝓝[>] (0:ℝ), Repeated T (K h) (U h) x (N h) ε δ := by
  obtain ⟨N,hN⟩ := p.schedule
  exact ⟨N,hN.grows,fun _ hx _ _ he hd => hN.repeatable hx he hd⟩

#print axioms Tracks.at_count
#print axioms Tracks.calibrated
#print axioms Tracks.repeatable

end ADM.Quantum.Osgood.Pair.Sequence
