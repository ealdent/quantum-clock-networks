import Paced
import Corner
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/- **Quantum clocks in the quantum geometry show the proper time.** A clock is a quantum system with finitely many energies. It rests at some distance from the axis, and its energy counts in the time that passes at its place. So its motion is driven by its own energy times an operator of the geometry, the rate. This file writes down the rate for every event by a rule that knows nothing about the state. It is made of two determinants of averages and of the energy of the waves. Any finite number of clocks at any places is put into the states with both polarizations. At large scales each clock moves by its own law for the proper time of the metric that solves Einstein's equations, and the geometry stays as it was. -/
namespace Clocks
open Swaps Mirror Weave Entries Glide Evolve Faithful Large Firm Offaxis Determinants Regained Adjoined Paced Applied Corner Rated
open Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

section rate
variable {b : ℝ} (hb : 1 / 2 < b)

/-- The natural order of the rows. -/
def rows (n : ℕ) : List (Fin n) := List.finRange n

/-- The determinant with `2N` rows and its adjoint. -/
noncomputable def small (N : ℕ) (x : ℝ × ℝ) (c : ℝ) : Waves →ₗ[ℂ] Space := matrix hb c (mode_continuous N) x (rows _)
noncomputable def small' (N : ℕ) (x : ℝ × ℝ) (c : ℝ) : Waves →ₗ[ℂ] Space := matrix hb c (mirrored_continuous (mode_continuous N)) x (rows _).reverse

/-- The determinant with one row more and its adjoint. -/
noncomputable def large (N : ℕ) (x : ℝ × ℝ) (c : ℝ) : Waves →ₗ[ℂ] Space := matrix hb c (more_continuous N) x (rows _)
noncomputable def large' (N : ℕ) (x : ℝ × ℝ) (c : ℝ) : Waves →ₗ[ℂ] Space := matrix hb c (mirrored_continuous (more_continuous N)) x (rows _).reverse

/-- The damping by one unit, `e^{-H}` with the energy `H` of the waves. -/
noncomputable def fade : Waves →ₗ[ℂ] Space := into.toLinearMap ∘ₗ slide (ahead 1 zero_le_one)

/-- The square root of the rate. The powers are such that the dampings next to the operators of the metric drop out. -/
noncomputable def half (N : ℕ) (Λ : ℝ) (x : ℝ × ℝ) (c : ℝ) : Space →L[ℂ] Space := power (1 / 4) Λ (large hb N x c) ∘L (power (-(1 / 8)) Λ (small hb N x c) ∘L power (-(b * (N + 1) / 2)) Λ fade)

/-- **The rate of a clock at the event `x`**, as an operator of the geometry. -/
noncomputable def rate (N : ℕ) (Λ : ℝ) (x : ℝ × ℝ) (c : ℝ) : Space →L[ℂ] Space := ContinuousLinearMap.adjoint (half hb N Λ x c) ∘L half hb N Λ x c

theorem rate_self (N : ℕ) (Λ : ℝ) (x : ℝ × ℝ) (c : ℝ) : IsSelfAdjoint (rate hb N Λ x c) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  show ⟪ContinuousLinearMap.adjoint (half hb N Λ x c) (half hb N Λ x c v), w⟫_ℂ = ⟪v, ContinuousLinearMap.adjoint (half hb N Λ x c) (half hb N Λ x c w)⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- The rate is never negative. -/
theorem rate_pos (N : ℕ) (Λ : ℝ) (x : ℝ × ℝ) (c : ℝ) (v : Space) : 0 ≤ (⟪v, rate hb N Λ x c v⟫_ℂ).re := by
  show 0 ≤ (⟪v, ContinuousLinearMap.adjoint (half hb N Λ x c) (half hb N Λ x c v)⟫_ℂ).re
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_nonneg (𝕜 := ℂ) (x := half hb N Λ x c v)

theorem half_adjoint (N : ℕ) (Λ : ℝ) (x : ℝ × ℝ) (c : ℝ) : ContinuousLinearMap.adjoint (half hb N Λ x c) = (power (-(b * (N + 1) / 2)) Λ fade ∘L power (-(1 / 8)) Λ (small hb N x c)) ∘L power (1 / 4) Λ (large hb N x c) := by
  have s : ∀ p X, ContinuousLinearMap.adjoint (power p Λ X) = power p Λ X := fun p X => (power_self p Λ X).adjoint_eq
  rw [half, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, s, s, s]
end rate

/-- Conjugate weights give the conjugate determinant, if the metric is real. -/
theorem classical_mirrored {n : ℕ} (α ν : ℝ) (q : Fin n → Fin n → ℝ → Bool × Bool → ℂ) (x : ℝ × ℝ) : classical (axial α ν) (fun i => mirrored (q i)) x = conj (classical (axial α ν) q x) := by
  rw [classical, classical, RingHom.map_det]
  congr 1
  ext i j
  show against (axial α ν) (mirrored (q i) j) x.1 x.2 = conj (against (axial α ν) (q i j) x.1 x.2)
  rw [against, against, ← integral_conj]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [mirrored, map_sum, map_mul, Complex.conj_ofReal]

section state
variable {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 < ν) {b : ℝ} (hb : 1 / 2 < b)
include α0 ν0

/-- Every determinant is sharp together with its adjoint. -/
theorem matrix_sharp {n : ℕ} {q : Fin n → Fin n → ℝ → Bool × Bool → ℂ} (hq : ∀ i j b, Continuous fun φ => q i j φ b) {x : ℝ × ℝ} (hx : x.1 ≠ 0) :
    Sharp (states α ν) (fun c => matrix hb c hq x (rows n)) (fun c => matrix hb c (mirrored_continuous hq) x (rows n).reverse) (classical (axial α ν) q x * (Real.exp (-(2 * b * n * Priced.worth α ν)) : ℂ)) where
  adjoint c w v := matrix_adjoint hb c hq x _ w v
  one := IsLittleO.of_norm_right (g' := states α ν) (turned_determinant α0 ν0 hb x hx hq (List.nodup_finRange n) (fun i => List.mem_finRange i) 0)
  two := by
    have := turned_determinant α0 ν0 hb x hx (mirrored_continuous hq) (List.nodup_reverse.mpr (List.nodup_finRange n)) (fun i => List.mem_reverse.mpr (List.mem_finRange i)) 0
    rw [classical_mirrored] at this
    rw [map_mul, Complex.conj_ofReal]
    exact IsLittleO.of_norm_right (g' := states α ν) this

/-- The energy of the waves is sharp. -/
theorem fade_sharp : Sharp (states α ν) (fun _ => fade) (fun _ => fade) (Real.exp (-Priced.worth α ν) : ℂ) := by
  have e := (shows α0 ν0 (b := 1) (by norm_num)).energy 1 zero_le_one
  rw [one_mul] at e
  refine ⟨fun _ w v => ?_, e, by rw [Complex.conj_ofReal]; exact e⟩
  have bar : (ahead 1 zero_le_one).bar = ahead 1 zero_le_one := Subtype.ext (Complex.conj_ofReal 1)
  show ⟪into (slide _ w), into v⟫_ℂ = ⟪into w, into (slide _ v)⟫_ℂ
  rw [LinearIsometry.inner_map_map, LinearIsometry.inner_map_map, slide_inner, bar]

/-- What the rate is at large scales, for `N` rows. -/
noncomputable def pace (α ν : ℝ) (N : ℕ) (x : ℝ × ℝ) : ℝ := (‖classical (axial α ν) (more N) x‖ ^ (1 / 4 : ℝ) * ‖classical (axial α ν) (mode N) x‖ ^ (-(1 / 8) : ℝ)) ^ 2

/-- The rate of a clock in the metric that solves Einstein's equations. -/
noncomputable def swift (α ν ρ τ : ℝ) : ℝ := Real.exp ((Entire.height α ν τ ρ + Tempo.tempo α ν ρ τ) / 2)

theorem pace_limit {ρ : ℝ} (ρ0 : 0 < ρ) (τ : ℝ) : Tendsto (fun N => pace α ν N (ρ, τ)) atTop (𝓝 (swift α ν ρ τ)) := by
  have a := (corner_limit α0 ν0 ρ0 τ).norm
  have d := (Lumped.rate_limit α0 ν0 ρ0 τ).norm
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at a d
  have t := ((a.rpow_const (p := 1 / 4) (Or.inl (Real.exp_pos _).ne')).mul (d.rpow_const (p := -(1 / 8)) (Or.inl (Real.exp_pos _).ne'))).pow 2
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_nat_mul] at t
  have e : ((2 : ℕ) : ℝ) * ((Entire.height α ν τ ρ + 2 * Tempo.tempo α ν ρ τ) * (1 / 4) + 2 * Tempo.tempo α ν ρ τ * -(1 / 8)) = (Entire.height α ν τ ρ + Tempo.tempo α ν ρ τ) / 2 := by push_cast; ring
  rw [e] at t
  exact t

/-- **The rate is sharp at large scales.** -/
theorem rate_sharp {ρ : ℝ} (ρ0 : 0 < ρ) (τ : ℝ) : ∀ᶠ N in atTop, ∀ᶠ Λ in atTop, Steady (states α ν) (rate hb N Λ (ρ, τ)) (pace α ν N (ρ, τ) : ℂ) := by
  have p1 : (Real.exp (Entire.height α ν τ ρ + 2 * Tempo.tempo α ν ρ τ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have p2 : (Real.exp (2 * Tempo.tempo α ν ρ τ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  filter_upwards [(corner_limit α0 ν0 ρ0 τ).eventually_ne p1, (Lumped.rate_limit α0 ν0 ρ0 τ).eventually_ne p2] with N h1 h2
  set E := Priced.worth α ν
  set d1 := classical (axial α ν) (more N) (ρ, τ)
  set d2 := classical (axial α ν) (mode N) (ρ, τ)
  let z1 : ℂ := d1 * (Real.exp (-(2 * b * (N + N + 1 : ℕ) * E)) : ℂ)
  let z2 : ℂ := d2 * (Real.exp (-(2 * b * (N + N : ℕ) * E)) : ℂ)
  let z3 : ℂ := (Real.exp (-E) : ℂ)
  have n1 : 0 < ‖z1‖ := norm_pos_iff.mpr (mul_ne_zero h1 (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'))
  have n2 : 0 < ‖z2‖ := norm_pos_iff.mpr (mul_ne_zero h2 (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'))
  have n3 : 0 < ‖z3‖ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have s1 : Sharp (states α ν) (large hb N (ρ, τ)) (large' hb N (ρ, τ)) z1 := matrix_sharp α0 ν0 hb (more_continuous N) (x := (ρ, τ)) ρ0.ne'
  have s2 : Sharp (states α ν) (small hb N (ρ, τ)) (small' hb N (ρ, τ)) z2 := matrix_sharp α0 ν0 hb (mode_continuous N) (x := (ρ, τ)) ρ0.ne'
  have s3 : Sharp (states α ν) (fun _ => fade) (fun _ => fade) z3 := fade_sharp α0 ν0
  have low : ∀ {z : ℂ}, 0 < ‖z‖ → ∀ᶠ Λ : ℝ in atTop, Λ⁻¹ ≤ ‖z‖ := fun h => tendsto_inv_atTop_zero.eventually_le_const h
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ‖z1‖, eventually_ge_atTop ‖z2‖, eventually_ge_atTop ‖z3‖, low n1, low n2, low n3] with Λ Λ1 u1 u2 u3 l1 l2 l3
  have t1 := power_steady s1 Λ1 l1 u1 (1 / 4)
  have t2 := power_steady s2 Λ1 l2 u2 (-(1 / 8))
  have t3 := power_steady s3 Λ1 l3 u3 (-(b * (N + 1) / 2))
  have h := t1.comp (t2.comp t3)
  have h' := (t3.comp t2).comp t1
  have r := h'.comp h
  have e : ‖z1‖ ^ (1 / 4 : ℝ) * (‖z2‖ ^ (-(1 / 8) : ℝ) * ‖z3‖ ^ (-(b * (N + 1) / 2))) = ‖d1‖ ^ (1 / 4 : ℝ) * ‖d2‖ ^ (-(1 / 8) : ℝ) := by
    simp only [z1, z2, z3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul]
    have k : Real.exp (-(2 * b * (N + N + 1 : ℕ) * E) * (1 / 4)) * (Real.exp (-(2 * b * (N + N : ℕ) * E) * -(1 / 8)) * Real.exp (-E * -(b * (N + 1) / 2))) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
      push_cast
      ring
    linear_combination (‖d1‖ ^ (1 / 4 : ℝ) * ‖d2‖ ^ (-(1 / 8) : ℝ)) * k
  have f : (((‖z3‖ ^ (-(b * (N + 1) / 2)) : ℝ) : ℂ) * ((‖z2‖ ^ (-(1 / 8) : ℝ) : ℝ) : ℂ) * ((‖z1‖ ^ (1 / 4 : ℝ) : ℝ) : ℂ)) * (((‖z1‖ ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((‖z2‖ ^ (-(1 / 8) : ℝ) : ℝ) : ℂ) * ((‖z3‖ ^ (-(b * (N + 1) / 2)) : ℝ) : ℂ))) = (pace α ν N (ρ, τ) : ℂ) := by
    rw [pace, ← e]
    push_cast
    ring
  rw [f] at r
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := r.bounded
    exact ⟨M, fun c => by rw [rate, half_adjoint]; exact hM c⟩
  · refine r.acts.congr_left fun c => ?_
    rw [rate, half_adjoint]
    rfl
end state

/-- **Many motions, one after the other.** The last one in the list comes first. -/
noncomputable def run {ι : Type*} (R : ι → ℝ → Space →L[ℂ] Space) (θ : ι → ℝ) (l : List ι) (c : ℝ) (v : Space) : Space := l.foldr (fun i w => drive (θ i) (R i c) w) v

/-- A run keeps all lengths. -/
theorem run_keeps {ι : Type*} {R : ι → ℝ → Space →L[ℂ] Space} (θ : ι → ℝ) {l : List ι} {c : ℝ} (hR : ∀ i, IsSelfAdjoint (R i c)) (v : Space) : ‖run R θ l c v‖ = ‖v‖ := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (drive_keeps (hR i) (θ i) _).trans ih

/-- **If every rate is sharp, a run is nearly a phase.** -/
theorem run_near {ι : Type*} {u : ℝ → Waves} {R : ι → ℝ → Space →L[ℂ] Space} {x : ι → ℝ} (θ : ι → ℝ) {l : List ι} (hR : ∀ i c, IsSelfAdjoint (R i c)) (h : ∀ i ∈ l, Steady u (R i) (x i : ℂ)) :
    (fun c => run R θ l c (into (u c)) - Complex.exp (-Complex.I * ((l.map fun i => θ i * x i).sum : ℝ)) • into (u c)) =o[atTop] fun c => into (u c) := by
  induction l with
  | nil => exact (isLittleO_zero _ _).congr_left fun c => by simp [run]
  | cons i l ih =>
    have a := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    have b := (h i List.mem_cons_self).acts
    set z := Complex.exp (-Complex.I * ((l.map fun i => θ i * x i).sum : ℝ))
    have a' : (fun c => drive (θ i) (R i c) (run R θ l c (into (u c)) - z • into (u c))) =o[atTop] fun c => into (u c) :=
      IsLittleO.of_norm_left (a.norm_left.congr_left fun c => (drive_keeps (hR i c) (θ i) _).symm)
    have b' : (fun c => drive (θ i) (R i c) (into (u c)) - Complex.exp (-(θ i : ℂ) * Complex.I * x i) • into (u c)) =o[atTop] fun c => into (u c) :=
      IsBigO.trans_isLittleO (IsBigO.of_bound |θ i| (Eventually.of_forall fun c => drive_near (hR i c) (θ i) (x i) _)) b
    refine (a'.add (b'.const_smul_left z)).congr_left fun c => ?_
    have e : Complex.exp (-Complex.I * (((i :: l).map fun i => θ i * x i).sum : ℝ)) = z * Complex.exp (-(θ i : ℂ) * Complex.I * x i) := by
      rw [← Complex.exp_add, List.map_cons, List.sum_cons]
      congr 1
      push_cast
      ring
    rw [e]
    show drive (θ i) (R i c) (run R θ l c (into (u c)) - z • into (u c)) + z • (drive (θ i) (R i c) (into (u c)) - _ • into (u c)) = drive (θ i) (R i c) (run R θ l c (into (u c))) - _
    rw [map_sub, map_smul, smul_sub, smul_smul]
    abel

/-- **Sums over equal steps go to the integral.** -/
theorem steps {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ} (T0 : 0 ≤ T) : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, T / n * f (T * k / n)) atTop (𝓝 (∫ t in (0 : ℝ)..T, f t)) := by
  rw [Metric.tendsto_atTop]
  intro η η0
  have uc := (isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff_le.mp uc (η / (2 * (T + 1))) (by positivity)
  obtain ⟨n0, hn0⟩ := exists_nat_gt (T / δ)
  refine ⟨max n0 1, fun n hn => ?_⟩
  have n1 : 1 ≤ n := (le_max_right _ _).trans hn
  have np : (0 : ℝ) < n := by exact_mod_cast n1
  have small : T / n ≤ δ := by
    rw [div_le_iff₀ np]
    have a : T / δ < n := hn0.trans_le (by exact_mod_cast (le_max_left _ _).trans hn)
    rw [div_lt_iff₀ δ0] at a
    linarith
  let a : ℕ → ℝ := fun k => T * k / n
  have step : ∀ k, a (k + 1) = a k + T / n := fun k => by simp only [a]; push_cast; ring
  have split : ∑ k ∈ Finset.range n, ∫ t in a k..a (k + 1), f t = ∫ t in (0 : ℝ)..T, f t := by
    have := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := MeasureTheory.volume) (a := a) (n := n) fun k _ => hf.intervalIntegrable _ _
    rw [this]
    have e0 : a 0 = 0 := by simp [a]
    have e1 : a n = T := by simp only [a]; field_simp
    rw [e0, e1]
  rw [dist_comm, dist_eq_norm, ← split, ← Finset.sum_sub_distrib]
  have h0 : 0 ≤ T / n := by positivity
  have one : ∀ k ∈ Finset.range n, ‖(∫ t in a k..a (k + 1), f t) - T / n * f (T * k / n)‖ ≤ η / (2 * (T + 1)) * (T / n) := fun k hk => by
    have e : T / n * f (T * k / n) = ∫ _ in a k..a (k + 1), f (a k) := by rw [intervalIntegral.integral_const, step, add_sub_cancel_left, smul_eq_mul]
    rw [e, ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
    have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1)) (f := fun t => f t - f (a k)) (C := η / (2 * (T + 1))) fun t ht => by
      rw [Set.uIoc_of_le (by rw [step]; linarith), step] at ht
      have k0 : 0 ≤ a k := by simp only [a]; positivity
      have k1 : a k + T / n ≤ T := by
        rw [← step]
        simp only [a]
        rw [div_le_iff₀ np]
        have : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Finset.mem_range.mp hk
        exact mul_le_mul_of_nonneg_left this T0
      rw [← dist_eq_norm]
      refine hδ t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (a k) ⟨k0, by linarith⟩ ?_
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    rwa [step, add_sub_cancel_left, abs_of_nonneg h0, ← step] at b
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans (Finset.sum_le_sum one)) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (n : ℝ) * (η / (2 * (T + 1)) * (T / n)) = η * (T / (2 * (T + 1))) := by field_simp
  rw [this]
  exact mul_lt_of_lt_one_right η0 ((div_lt_one (by positivity)).mpr (by linarith))

#print axioms rate_self
#print axioms rate_pos
#print axioms half_adjoint
#print axioms classical_mirrored
#print axioms matrix_sharp
#print axioms fade_sharp
#print axioms pace_limit
#print axioms rate_sharp
#print axioms run_keeps
#print axioms run_near
#print axioms steps
end Clocks
