import Superposed

/- **One limit instead of four.** The theorems on the clocks have four numbers that become large one after the other: the steps, the rows of the determinants, the bound for the rate, and the scale of the wave. Here the first three are chosen as functions of the scale. Then only one limit is left. -/
namespace Chosen
open Swaps Mirror Weave Entries Glide Evolve Faithful Regained Adjoined Paced Applied Clocks Proper Definite Readings Superposed
open Filter Topology Asymptotics

/-- **A choice along a diagonal.** If for each `k` some `p` has the first `k` properties for all large `c`, then one can let `p` depend on `c` so that it has every property for all large `c`. -/
theorem diagonal {P : Type*} {Q : ℕ → ℝ → P → Prop} (h : ∀ k, ∃ p, ∀ᶠ c in atTop, ∀ j ≤ k, Q j c p) : ∃ p : ℝ → P, ∀ k, ∀ᶠ c in atTop, Q k c (p c) := by
  classical
  choose p hp using h
  choose C hC using fun k => eventually_atTop.mp (hp k)
  let K := fun c : ℝ => Nat.findGreatest (fun k => C k ≤ c) ⌈c⌉₊
  refine ⟨fun c => p (K c), fun k => ?_⟩
  filter_upwards [eventually_ge_atTop (C k), eventually_ge_atTop (k : ℝ)] with c h1 h2
  have l : k ≤ ⌈c⌉₊ := by exact_mod_cast h2.trans (Nat.le_ceil c)
  exact hC (K c) c (Nat.findGreatest_spec (P := fun k => C k ≤ c) l h1) k (Nat.le_findGreatest l h1)

/-- The same for three numbers that become large one after the other. -/
theorem path {f : ℕ → ℕ → ℝ → ℝ → ℝ} {g : ℝ → ℝ} (g0 : ∀ c, 0 ≤ g c) (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ᶠ N in atTop, ∀ᶠ Λ in atTop, ∀ᶠ c in atTop, f n N Λ c ≤ η * g c) :
    ∃ (n N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧ ∀ η : ℝ, 0 < η → ∀ᶠ c in atTop, f (n c) (N c) (Λ c) c ≤ η * g c := by
  obtain ⟨p, hp⟩ := diagonal (P := ℕ × ℕ × ℝ) (Q := fun k c p => k ≤ p.1 ∧ k ≤ p.2.1 ∧ (k : ℝ) ≤ p.2.2 ∧ f p.1 p.2.1 p.2.2 c ≤ 1 / (k + 1) * g c) fun k => by
    obtain ⟨n, hn, n1⟩ := ((h (1 / (k + 1)) (by positivity)).and (eventually_ge_atTop k)).exists
    obtain ⟨N, hN, N1⟩ := (hn.and (eventually_ge_atTop k)).exists
    obtain ⟨Λ, hΛ, Λ1⟩ := (hN.and (eventually_ge_atTop (k : ℝ))).exists
    refine ⟨(n, N, Λ), hΛ.mono fun c hc j hj => ⟨hj.trans n1, hj.trans N1, le_trans (by exact_mod_cast hj) Λ1, hc.trans (mul_le_mul_of_nonneg_right ?_ (g0 c))⟩⟩
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  refine ⟨fun c => (p c).1, fun c => (p c).2.1, fun c => (p c).2.2, tendsto_atTop.mpr fun k => (hp k).mono fun c h => h.1, tendsto_atTop.mpr fun k => (hp k).mono fun c h => h.2.1, tendsto_atTop.mpr fun r => ?_, fun η η0 => ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_ge r
    exact (hp k).mono fun c h => hk.trans h.2.2.1
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt η0
    exact (hp k).mono fun c h => h.2.2.2.trans (mul_le_mul_of_nonneg_right hk.le (g0 c))

section one
variable {u : ℝ → Waves} {M : Bool → Bool → ℝ → ℂ} {E : ℝ} {H γ : ℝ → ℝ → ℝ} (g : Known u M E H γ) {L : Type*} [Fintype L] {m : ℕ} {b : ℝ} (hb : 1 / 2 < b)
include g

/-- **One operator for the rate of a clock, with one limit.** For each scale `c` of the wave there is one bounded self-adjoint operator made from the quantum metric alone. When the scale grows, its value in the state is the rate `√(-g₀₀)` of the metric with the functions `H` and `γ`. -/
theorem rate_true {ρ : ℝ} (ρ0 : 0 < ρ) (τ : ℝ) : ∃ (N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧
    Acts u (fun c => rate hb (N c) (Λ c) (ρ, τ) c (into (u c))) (swift H γ ρ τ : ℂ) := by
  obtain ⟨-, N, Λ, -, x, y, h⟩ := path (f := fun _ N Λ c => ‖rate hb N Λ (ρ, τ) c (into (u c)) - (swift H γ ρ τ : ℂ) • into (u c)‖) (g := fun c => ‖u c‖) (fun c => norm_nonneg _) fun η η0 => Eventually.of_forall fun _ => by
    filter_upwards [rate_sharp g hb ρ0 τ, (tendsto_iff_norm_sub_tendsto_zero.mp (pace_limit g ρ0 τ)).eventually_le_const (by positivity : 0 < η / 2)] with N h p
    filter_upwards [h] with Λ h
    filter_upwards [isLittleO_iff.mp h.acts (by positivity : 0 < η / 2)] with c h
    have e : rate hb N Λ (ρ, τ) c (into (u c)) - (swift H γ ρ τ : ℂ) • into (u c) = (rate hb N Λ (ρ, τ) c (into (u c)) - (pace M N (ρ, τ) : ℂ) • into (u c)) + ((pace M N (ρ, τ) - swift H γ ρ τ : ℝ) : ℂ) • into (u c) := by
      rw [Complex.ofReal_sub, sub_smul]; abel
    rw [into.norm_map] at h
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, into.norm_map]
    have := mul_le_mul_of_nonneg_right p (norm_nonneg (u c))
    linarith
  exact ⟨N, Λ, x, y, isLittleO_iff.mpr fun {η} η0 => h η η0⟩

/-- **Quantum clocks show the proper time of general relativity, with one limit.** For each scale `c` of the wave there is one motion of the geometry and the clocks together. When the scale grows, the clocks after this motion have moved by their proper times, and the geometry is the same as before. -/
theorem clocks_true {ρ : Fin m → ℝ} (ρ0 : ∀ j, 0 < ρ j) (ε : L → Fin m → ℝ) (φ : L → ℂ) {T : ℝ} (T0 : 0 ≤ T) :
    ∃ (n N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧
      (fun c => evolve hb (N c) (Λ c) ρ T (n c) ε c (beside φ (into (u c))) - beside (after ε (fun j => proper H γ (ρ j) T) φ) (into (u c))) =o[atTop] u := by
  obtain ⟨n, N, Λ, a, b, c, h⟩ := path (f := fun n N Λ c => ‖evolve hb N Λ ρ T n ε c (beside φ (into (u c))) - beside (after ε (fun j => proper H γ (ρ j) T) φ) (into (u c))‖) (g := fun c => ‖u c‖) (fun c => norm_nonneg _) fun η η0 => clocks_show g hb ρ0 ε φ T0 η0
  exact ⟨n, N, Λ, a, b, c, isLittleO_iff.mpr fun {η} η0 => h η η0⟩
end one

section many
variable {K : Type*} [Fintype K] {u : K → ℝ → Waves} {M : K → Bool → Bool → ℝ → ℂ} {E : K → ℝ} {H γ : K → ℝ → ℝ → ℝ} (g : ∀ k, Known (u k) (M k) (E k) (H k) (γ k)) (a : K → ℂ)
variable {L : Type*} [Fintype L] {m : ℕ} {b : ℝ} (hb : 1 / 2 < b)
include g

/-- **The clocks in a superposition of spacetimes, with one limit.** -/
theorem superposed_true {ρ : Fin m → ℝ} (ρ0 : ∀ j, 0 < ρ j) (ε : L → Fin m → ℝ) (φ : L → ℂ) {T : ℝ} (T0 : 0 ≤ T) :
    ∃ (n N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧
      Tendsto (fun c => evolve hb (N c) (Λ c) ρ T (n c) ε c (beside φ (mixed u a c)) - branched u H γ a ρ T ε φ c) atTop (𝓝 0) := by
  obtain ⟨n, N, Λ, x, y, z, h⟩ := path (f := fun n N Λ c => ‖evolve hb N Λ ρ T n ε c (beside φ (mixed u a c)) - branched u H γ a ρ T ε φ c‖) (g := fun _ => 1) (fun c => zero_le_one) fun η η0 => by simpa only [mul_one] using superposed g a hb ρ0 ε φ T0 η0
  refine ⟨n, N, Λ, x, y, z, Metric.tendsto_nhds.mpr fun η η0 => ?_⟩
  filter_upwards [h (η / 2) (by positivity)] with c h
  rw [dist_zero_right]
  linarith
end many

/-- **Time is undecided in a superposition of spacetimes, with one limit.** -/
theorem undecided_true {u : Bool → ℝ → Waves} {M : Bool → Bool → Bool → ℝ → ℂ} {E : Bool → ℝ} {H γ : Bool → ℝ → ℝ → ℝ} (g : ∀ k, Known (u k) (M k) (E k) (H k) (γ k)) (told : Told (H true) (γ true) (H false) (γ false)) {b : ℝ} (hb : 1 / 2 < b) :
    ∃ ρ, 0 < ρ ∧ ∃ T, 0 ≤ T ∧ ∃ ω, 0 < ω ∧ ∀ a : Bool → ℂ, ∃ (n N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧
      Tendsto (fun c => ‖alone (evolve hb (N c) (Λ c) (fun _ => ρ) T (n c) (levels ω) c (beside start (mixed u a c))) true false‖) atTop (𝓝 (|‖a true‖ ^ 2 - ‖a false‖ ^ 2| / 2)) := by
  obtain ⟨ρ, ρ0, T, T0, ω, ω0, h⟩ := undecided g told hb
  refine ⟨ρ, ρ0, T, T0, ω, ω0, fun a => ?_⟩
  obtain ⟨n, N, Λ, x, y, z, h⟩ := path (g := fun _ => 1) (fun c => zero_le_one) fun η η0 => by simpa only [mul_one] using h a η η0
  refine ⟨n, N, Λ, x, y, z, Metric.tendsto_nhds.mpr fun η η0 => ?_⟩
  filter_upwards [h (η / 2) (by positivity)] with c h
  rw [Real.dist_eq]
  linarith

/-- **Clocks in the spacetime with both polarizations.** The clocks move by the integrals of `√(-g₀₀)` for the metric that solves Einstein's equations. -/
theorem clocks_turned {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 < ν) {L : Type*} [Fintype L] {m : ℕ} {b : ℝ} (hb : 1 / 2 < b) {ρ : Fin m → ℝ} (ρ0 : ∀ j, 0 < ρ j) (ε : L → Fin m → ℝ) (φ : L → ℂ) {T : ℝ} (T0 : 0 ≤ T) :
    (∀ j k x, 0 < x 1 → Curvature.ricci (Entire.spacetime α ν) j k x = 0) ∧ ∃ (n N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧
      (fun c => evolve hb (N c) (Λ c) ρ T (n c) ε c (beside φ (into (states α ν c))) - beside (after ε (fun j => ∫ t in (0 : ℝ)..T, √(-Entire.spacetime α ν ![t, ρ j, 0, 0] 0 0)) φ) (into (states α ν c))) =o[atTop] states α ν := by
  refine ⟨fun j k x hx => Entire.vacuum α0 ν0 j k x hx, ?_⟩
  simp only [← turned_proper]
  exact clocks_true (turned_known α0 ν0) hb ρ0 ε φ T0

/-- **Clocks in the spacetime of any number of pulses.** Here, too, the clocks move by the integrals of `√(-g₀₀)` for the metric that solves Einstein's equations. -/
theorem clocks_pulses {Q : List (ℂ × ℝ)} {ξ : ℝ} (ξ0 : 0 < ξ) (hQ : ∀ p ∈ Q, ξ ≤ p.1.re ∧ 0 ≤ p.2) {L : Type*} [Fintype L] {m : ℕ} {b : ℝ} (hb : 1 / 2 < b) {ρ : Fin m → ℝ} (ρ0 : ∀ j, 0 < ρ j) (ε : L → Fin m → ℝ) (φ : L → ℂ) {T : ℝ} (T0 : 0 ≤ T) :
    (∀ j k x, 0 < x 1 → Curvature.ricci (Curvature.metric (tall Q) (quick Q)) j k x = 0) ∧ ∃ (n N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧
      (fun c => evolve hb (N c) (Λ c) ρ T (n c) ε c (beside φ (into (train Q c))) - beside (after ε (fun j => ∫ t in (0 : ℝ)..T, √(-Curvature.metric (tall Q) (quick Q) ![t, ρ j, 0, 0] 0 0)) φ) (into (train Q c))) =o[atTop] train Q := by
  refine ⟨fun j k x hx => Curvature.pulse_empty (positive ξ0 hQ) j k x hx, ?_⟩
  simp only [← train_proper]
  exact clocks_true (train_known ξ0 hQ) hb ρ0 ε φ T0

/-- What `undecided_true` says about two states: some clock shows less and less of its motion if the probabilities of the two spacetimes get equal. -/
def Loses {b : ℝ} (hb : 1 / 2 < b) (u : Bool → ℝ → Waves) : Prop := ∃ ρ, 0 < ρ ∧ ∃ T, 0 ≤ T ∧ ∃ ω, 0 < ω ∧ ∀ a : Bool → ℂ, ∃ (n N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧
  Tendsto (fun c => ‖alone (evolve hb (N c) (Λ c) (fun _ => ρ) T (n c) (levels ω) c (beside start (mixed u a c))) true false‖) atTop (𝓝 (|‖a true‖ ^ 2 - ‖a false‖ ^ 2| / 2))

/-- **Two different spacetimes with both polarizations in a superposition**: some clock loses its time. -/
theorem loses_turned {α ν α' ν' : ℝ} (α0 : 0 < α) (ν0 : 0 < ν) (α0' : 0 < α') (ν0' : 0 < ν') (ne : (α, ν) ≠ (α', ν')) {b : ℝ} (hb : 1 / 2 < b) : Loses hb fun k => if k then states α ν else states α' ν' :=
  undecided_true (M := fun k => if k then Rated.axial α ν else Rated.axial α' ν') (E := fun k => if k then Priced.worth α ν else Priced.worth α' ν')
    (H := fun k => if k then Entire.height α ν else Entire.height α' ν') (γ := fun k => if k then fun τ ρ => Tempo.tempo α ν ρ τ else fun τ ρ => Tempo.tempo α' ν' ρ τ)
    (fun k => by cases k; exacts [turned_known α0' ν0', turned_known α0 ν0]) (told_turned α0 ν0 α0' ν0' ne) hb

/-- **Two different spacetimes with pulses in a superposition**: some clock loses its time. -/
theorem loses_pulses {Q Q' : List (ℂ × ℝ)} {ξ ξ' : ℝ} (ξ0 : 0 < ξ) (hQ : ∀ p ∈ Q, ξ ≤ p.1.re ∧ 0 ≤ p.2) (ξ0' : 0 < ξ') (hQ' : ∀ p ∈ Q', ξ' ≤ p.1.re ∧ 0 ≤ p.2) (ne : Curvature.metric (tall Q) (quick Q) ≠ Curvature.metric (tall Q') (quick Q')) {b : ℝ} (hb : 1 / 2 < b) : Loses hb fun k => if k then train Q else train Q' :=
  undecided_true (M := fun k => if k then Firm.shaped (Fleet.tones Q) else Firm.shaped (Fleet.tones Q')) (E := fun k => if k then Fleet.energy Q else Fleet.energy Q')
    (H := fun k => if k then tall Q else tall Q') (γ := fun k => if k then quick Q else quick Q')
    (fun k => by cases k; exacts [train_known ξ0' hQ', train_known ξ0 hQ]) (told_pulses (positive ξ0 hQ) (positive ξ0' hQ') ne) hb

#print axioms diagonal
#print axioms path
#print axioms rate_true
#print axioms clocks_true
#print axioms superposed_true
#print axioms undecided_true
#print axioms clocks_turned
#print axioms clocks_pulses
#print axioms loses_turned
#print axioms loses_pulses
end Chosen
