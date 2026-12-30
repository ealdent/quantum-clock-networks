import Superposed

/- **One limit instead of four.** The theorems on the clocks have four numbers that become large one after the other: the steps, the rows of the determinants, the bound for the rate, and the scale of the wave. Here the first three are chosen as functions of the scale. Then only one limit is left. -/
namespace Chosen
open Swaps Mirror Weave Entries Glide Evolve Faithful Regained Adjoined Paced Applied Clocks Proper Readings Superposed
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
variable {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 < ν) {L : Type*} [Fintype L] {m : ℕ} {b : ℝ} (hb : 1 / 2 < b)
include α0 ν0

/-- **One operator for the rate of a clock, with one limit.** For each scale `c` of the wave there is one bounded self-adjoint operator made from the quantum metric alone. When the scale grows, its value in the state is the rate `√(-g₀₀)` of the metric that solves Einstein's equations. -/
theorem rate_true {ρ : ℝ} (ρ0 : 0 < ρ) (τ : ℝ) : ∃ (N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧
    Acts (states α ν) (fun c => rate hb (N c) (Λ c) (ρ, τ) c (into (states α ν c))) (√(-Entire.spacetime α ν ![τ, ρ, 0, 0] 0 0) : ℂ) := by
  obtain ⟨-, N, Λ, -, x, y, h⟩ := path (f := fun _ N Λ c => ‖rate hb N Λ (ρ, τ) c (into (states α ν c)) - (swift α ν ρ τ : ℂ) • into (states α ν c)‖) (g := fun c => ‖states α ν c‖) (fun c => norm_nonneg _) fun η η0 => Eventually.of_forall fun _ => by
    filter_upwards [rate_sharp α0 ν0 hb ρ0 τ, (tendsto_iff_norm_sub_tendsto_zero.mp (pace_limit α0 ν0 ρ0 τ)).eventually_le_const (by positivity : 0 < η / 2)] with N h p
    filter_upwards [h] with Λ h
    filter_upwards [isLittleO_iff.mp h.acts (by positivity : 0 < η / 2)] with c h
    have e : rate hb N Λ (ρ, τ) c (into (states α ν c)) - (swift α ν ρ τ : ℂ) • into (states α ν c) = (rate hb N Λ (ρ, τ) c (into (states α ν c)) - (pace α ν N (ρ, τ) : ℂ) • into (states α ν c)) + ((pace α ν N (ρ, τ) - swift α ν ρ τ : ℝ) : ℂ) • into (states α ν c) := by
      rw [Complex.ofReal_sub, sub_smul]; abel
    rw [into.norm_map] at h
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, into.norm_map]
    have := mul_le_mul_of_nonneg_right p (norm_nonneg (states α ν c))
    linarith
  rw [root_rate]
  exact ⟨N, Λ, x, y, isLittleO_iff.mpr fun {η} η0 => h η η0⟩

/-- **Quantum clocks show the proper time of general relativity, with one limit.** For each scale `c` of the wave there is one motion of the geometry and the clocks together. When the scale grows, the clocks after this motion have moved by their proper times, and the geometry is the same as before. -/
theorem clocks_true {ρ : Fin m → ℝ} (ρ0 : ∀ j, 0 < ρ j) (ε : L → Fin m → ℝ) (φ : L → ℂ) {T : ℝ} (T0 : 0 ≤ T) :
    ∃ (n N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧
      (fun c => evolve hb (N c) (Λ c) ρ T (n c) ε c (beside φ (into (states α ν c))) - beside (after ε (fun j => proper α ν (ρ j) T) φ) (into (states α ν c))) =o[atTop] states α ν := by
  obtain ⟨n, N, Λ, a, b, c, h⟩ := path (f := fun n N Λ c => ‖evolve hb N Λ ρ T n ε c (beside φ (into (states α ν c))) - beside (after ε (fun j => proper α ν (ρ j) T) φ) (into (states α ν c))‖) (g := fun c => ‖states α ν c‖) (fun c => norm_nonneg _) fun η η0 => clocks_show α0 ν0 hb ρ0 ε φ T0 η0
  exact ⟨n, N, Λ, a, b, c, isLittleO_iff.mpr fun {η} η0 => h η η0⟩
end one

section many
variable {K : Type*} [Fintype K] {α ν : K → ℝ} (α0 : ∀ k, 0 < α k) (ν0 : ∀ k, 0 < ν k) (a : K → ℂ)
variable {L : Type*} [Fintype L] {m : ℕ} {b : ℝ} (hb : 1 / 2 < b)
include α0 ν0

/-- **The clocks in a superposition of spacetimes, with one limit.** -/
theorem superposed_true {ρ : Fin m → ℝ} (ρ0 : ∀ j, 0 < ρ j) (ε : L → Fin m → ℝ) (φ : L → ℂ) {T : ℝ} (T0 : 0 ≤ T) :
    ∃ (n N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧
      Tendsto (fun c => evolve hb (N c) (Λ c) ρ T (n c) ε c (beside φ (mixed α ν a c)) - branched α ν a ρ T ε φ c) atTop (𝓝 0) := by
  obtain ⟨n, N, Λ, x, y, z, h⟩ := path (f := fun n N Λ c => ‖evolve hb N Λ ρ T n ε c (beside φ (mixed α ν a c)) - branched α ν a ρ T ε φ c‖) (g := fun _ => 1) (fun c => zero_le_one) fun η η0 => by simpa only [mul_one] using superposed α0 ν0 a hb ρ0 ε φ T0 η0
  refine ⟨n, N, Λ, x, y, z, Metric.tendsto_nhds.mpr fun η η0 => ?_⟩
  filter_upwards [h (η / 2) (by positivity)] with c h
  rw [dist_zero_right]
  linarith
end many

/-- **Time is undecided in a superposition of spacetimes, with one limit.** -/
theorem undecided_true {α ν : Bool → ℝ} (α0 : ∀ k, 0 < α k) (ν0 : ∀ k, 0 < ν k) (ne : (α true, ν true) ≠ (α false, ν false)) {b : ℝ} (hb : 1 / 2 < b) :
    ∃ ρ, 0 < ρ ∧ ∃ T, 0 ≤ T ∧ ∃ ω, 0 < ω ∧ ∀ a : Bool → ℂ, ∃ (n N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧
      Tendsto (fun c => ‖alone (evolve hb (N c) (Λ c) (fun _ => ρ) T (n c) (levels ω) c (beside start (mixed α ν a c))) true false‖) atTop (𝓝 (|‖a true‖ ^ 2 - ‖a false‖ ^ 2| / 2)) := by
  obtain ⟨ρ, ρ0, T, T0, ω, ω0, h⟩ := undecided α0 ν0 ne hb
  refine ⟨ρ, ρ0, T, T0, ω, ω0, fun a => ?_⟩
  obtain ⟨n, N, Λ, x, y, z, h⟩ := path (g := fun _ => 1) (fun c => zero_le_one) fun η η0 => by simpa only [mul_one] using h a η η0
  refine ⟨n, N, Λ, x, y, z, Metric.tendsto_nhds.mpr fun η η0 => ?_⟩
  filter_upwards [h (η / 2) (by positivity)] with c h
  rw [Real.dist_eq]
  linarith

#print axioms diagonal
#print axioms path
#print axioms rate_true
#print axioms clocks_true
#print axioms superposed_true
#print axioms undecided_true
end Chosen
