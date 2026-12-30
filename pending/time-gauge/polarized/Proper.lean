import Clocks

/- **What the clocks show.** Any finite number of quantum clocks rests at any places in the quantum geometry. In the states with both polarizations, at large scales, each clock moves by its own law for the proper time along its line in the metric that solves Einstein's equations. The geometry stays as it was, and the clocks stay independent of it. So if one compares two clocks, one finds the difference that general relativity predicts, and the time in the equations drops out. -/
namespace Proper
open Swaps Mirror Weave Entries Glide Evolve Faithful Regained Adjoined Paced Applied Clocks
open Filter Topology Asymptotics MeasureTheory
open scoped ComplexConjugate InnerProductSpace

section state
variable {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 < ν)

/-- **The proper time** along the line at the distance `ρ` from the axis, until the time `T`: the integral of `√(-g₀₀)` for the metric of `Entire`. -/
noncomputable def proper (α ν ρ T : ℝ) : ℝ := ∫ t in (0 : ℝ)..T, √(-Entire.spacetime α ν ![t, ρ, 0, 0] 0 0)

theorem root_rate (ρ t : ℝ) : √(-Entire.spacetime α ν ![t, ρ, 0, 0] 0 0) = swift α ν ρ t := by
  have e : -Entire.spacetime α ν ![t, ρ, 0, 0] 0 0 = Real.exp (Entire.height α ν t ρ + Tempo.tempo α ν ρ t) := by
    rw [Real.exp_add]
    show -(-(Real.exp (Entire.height α ν t ρ) * Real.exp (Tempo.tempo α ν ρ t))) = _
    ring
  rw [e, swift, ← Real.exp_half]

include α0 ν0 in
theorem swift_continuous {ρ : ℝ} (ρ0 : 0 < ρ) : Continuous (swift α ν ρ) := by
  have h : Continuous fun t => Entire.height α ν t ρ := continuous_iff_continuousAt.mpr fun t => (Entire.height_two α0 ν0 t ρ ρ0).1.continuousAt
  have g : Continuous fun t => Tempo.tempo α ν ρ t := continuous_iff_continuousAt.mpr fun t => (Tempo.tempo_two α0 ν0 t ρ ρ0).1.continuousAt
  exact Real.continuous_exp.comp ((h.add g).div_const 2)

theorem proper_swift (ρ T : ℝ) : proper α ν ρ T = ∫ t in (0 : ℝ)..T, swift α ν ρ t := by simp only [proper, root_rate]

variable {m : ℕ} {b : ℝ} (hb : 1 / 2 < b)

/-- The numbers of the single motions: first the step in time, then the clock. The last one in the list comes first. -/
def order (n m : ℕ) : List (ℕ × Fin m) := (List.range n).reverse ×ˢ List.finRange m

/-- **The motion of `m` clocks** at the distances `ρ`, from the time zero until `T`, in `n` steps. The clock `j` has the energy `ε j`. In each step it moves by its energy times the rate at its place. -/
noncomputable def journey (N : ℕ) (Λ : ℝ) (ρ : Fin m → ℝ) (T : ℝ) (n : ℕ) (ε : Fin m → ℝ) (c : ℝ) (v : Space) : Space :=
  run (fun i : ℕ × Fin m => rate hb N Λ (ρ i.2, T * i.1 / n)) (fun i => T / n * ε i.2) (order n m) c v

theorem order_sum (n m : ℕ) (f : ℕ × Fin m → ℝ) : ((order n m).map f).sum = ∑ k ∈ Finset.range n, ∑ j, f (k, j) := by
  have nd : (order n m).Nodup := (List.nodup_reverse.mpr List.nodup_range).product (List.nodup_finRange m)
  rw [← List.sum_toFinset f nd, ← Finset.sum_product']
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ⟨k, j⟩
  simp [order]

variable {L : Type*} [Fintype L]

/-- States of the geometry and the clocks together. The label `l` stands for one value of the energy of each clock. -/
abbrev World (L : Type*) [Fintype L] := PiLp 2 fun _ : L => Space

/-- The geometry in the state `v`, and the clocks in the state with the amplitudes `φ`. -/
noncomputable def beside (φ : L → ℂ) (v : Space) : World L := WithLp.toLp 2 fun l => φ l • v

/-- The motion of the whole. -/
noncomputable def evolve (N : ℕ) (Λ : ℝ) (ρ : Fin m → ℝ) (T : ℝ) (n : ℕ) (ε : L → Fin m → ℝ) (c : ℝ) (Ψ : World L) : World L := WithLp.toLp 2 fun l => journey hb N Λ ρ T n (ε l) c (Ψ l)

/-- The motion keeps the length of every state of the whole. -/
theorem evolve_keeps (N : ℕ) (Λ : ℝ) (ρ : Fin m → ℝ) (T : ℝ) (n : ℕ) (ε : L → Fin m → ℝ) (c : ℝ) (Ψ : World L) : ‖evolve hb N Λ ρ T n ε c Ψ‖ = ‖Ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun l _ => congrArg (· ^ 2) (run_keeps (R := fun i : ℕ × Fin m => rate hb N Λ (ρ i.2, T * i.1 / n)) _ (fun i => rate_self hb N Λ _ c) (Ψ l))

theorem world_norm (Ψ : World L) : ‖Ψ‖ ≤ ∑ l, ‖Ψ l‖ := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun l _ => norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun l _ => norm_nonneg _

/-- **The clocks after their proper times** `s j`: each energy gives its own phase. -/
noncomputable def after (ε : L → Fin m → ℝ) (s : Fin m → ℝ) (φ : L → ℂ) (l : L) : ℂ := Complex.exp (-Complex.I * (∑ j, ε l j * s j : ℝ)) * φ l

include α0 ν0

/-- One set of energies. -/
theorem journey_near {ρ : Fin m → ℝ} (ρ0 : ∀ j, 0 < ρ j) (ε : Fin m → ℝ) {T : ℝ} (T0 : 0 ≤ T) {η : ℝ} (η0 : 0 < η) :
    ∀ᶠ n in atTop, ∀ᶠ N in atTop, ∀ᶠ Λ in atTop, ∀ᶠ c in atTop, ‖journey hb N Λ ρ T n ε c (into (states α ν c)) - Complex.exp (-Complex.I * (∑ j, ε j * proper α ν (ρ j) T : ℝ)) • into (states α ν c)‖ ≤ η * ‖states α ν c‖ := by
  have cont : Continuous fun x : ℝ => Complex.exp (-Complex.I * (x : ℂ)) := by fun_prop
  have lim : Tendsto (fun n : ℕ => ∑ j, ε j * ∑ k ∈ Finset.range n, T / n * swift α ν (ρ j) (T * k / n)) atTop (𝓝 (∑ j, ε j * proper α ν (ρ j) T)) :=
    tendsto_finset_sum _ fun j _ => (by rw [proper_swift]; exact steps (swift_continuous α0 ν0 (ρ0 j)) T0 : Tendsto _ _ _).const_mul (ε j)
  have l1 := tendsto_iff_norm_sub_tendsto_zero.mp ((cont.tendsto _).comp lim)
  filter_upwards [l1.eventually_le_const (by positivity : 0 < η / 3)] with n hn
  have limN : Tendsto (fun N : ℕ => ∑ j, ε j * ∑ k ∈ Finset.range n, T / n * pace α ν N (ρ j, T * k / n)) atTop (𝓝 (∑ j, ε j * ∑ k ∈ Finset.range n, T / n * swift α ν (ρ j) (T * k / n))) :=
    tendsto_finset_sum _ fun j _ => (tendsto_finset_sum _ fun k _ => (pace_limit α0 ν0 (ρ0 j) _).const_mul _).const_mul _
  have l2 := tendsto_iff_norm_sub_tendsto_zero.mp ((cont.tendsto _).comp limN)
  have sharp : ∀ᶠ N in atTop, ∀ i ∈ (Finset.range n ×ˢ (Finset.univ : Finset (Fin m))), ∀ᶠ Λ in atTop, Steady (states α ν) (rate hb N Λ (ρ i.2, T * i.1 / n)) (pace α ν N (ρ i.2, T * i.1 / n) : ℂ) :=
    (Filter.eventually_all_finset _).mpr fun i _ => rate_sharp α0 ν0 hb (ρ0 i.2) _
  filter_upwards [l2.eventually_le_const (by positivity : 0 < η / 3), sharp] with N hN sN
  filter_upwards [(Filter.eventually_all_finset _).mpr sN] with Λ hΛ
  have r := run_near (u := states α ν) (R := fun i : ℕ × Fin m => rate hb N Λ (ρ i.2, T * i.1 / n)) (x := fun i => pace α ν N (ρ i.2, T * i.1 / n)) (fun i => T / n * ε i.2) (l := order n m) (fun i c => rate_self hb N Λ _ c) fun i hi => hΛ i (by
    have h := (List.pair_mem_product (x := i.1) (y := i.2)).mp hi
    simpa using h.1)
  have sum : ((order n m).map fun i : ℕ × Fin m => T / n * ε i.2 * pace α ν N (ρ i.2, T * i.1 / n)).sum = ∑ j, ε j * ∑ k ∈ Finset.range n, T / n * pace α ν N (ρ j, T * k / n) := by
    rw [order_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [sum] at r
  filter_upwards [isLittleO_iff.mp r (by positivity : 0 < η / 3)] with c hc
  set v := into (states α ν c)
  have nv : ‖v‖ = ‖states α ν c‖ := into.norm_map _
  rw [nv] at hc
  set z := Complex.exp (-Complex.I * (∑ j, ε j * proper α ν (ρ j) T : ℝ))
  set z1 := Complex.exp (-Complex.I * (∑ j, ε j * ∑ k ∈ Finset.range n, T / n * swift α ν (ρ j) (T * k / n) : ℝ))
  set z2 := Complex.exp (-Complex.I * (∑ j, ε j * ∑ k ∈ Finset.range n, T / n * pace α ν N (ρ j, T * k / n) : ℝ))
  have e : journey hb N Λ ρ T n ε c v - z • v = (journey hb N Λ ρ T n ε c v - z2 • v) + (z2 - z1) • v + (z1 - z) • v := by
    rw [sub_smul, sub_smul]; abel
  rw [e]
  refine norm_add₃_le.trans ?_
  rw [norm_smul, norm_smul, nv]
  have p := norm_nonneg (states α ν c)
  have a : ‖z2 - z1‖ * ‖states α ν c‖ ≤ η / 3 * ‖states α ν c‖ := mul_le_mul_of_nonneg_right hN p
  have a' : ‖z1 - z‖ * ‖states α ν c‖ ≤ η / 3 * ‖states α ν c‖ := mul_le_mul_of_nonneg_right hn p
  have a'' : ‖journey hb N Λ ρ T n ε c v - z2 • v‖ ≤ η / 3 * ‖states α ν c‖ := hc
  linarith

/-- **Quantum clocks show the proper time of general relativity.** Put any finite number of clocks with finitely many energies at any places away from the axis, in any state `φ`, also with entanglement between them. Let the geometry be in the state with both polarizations. For many steps, many rows, a high bound for the rate and large scales, the whole is as near as one likes to the same geometry, next to clocks of which each has moved by its own law for its proper time. -/
theorem clocks_show {ρ : Fin m → ℝ} (ρ0 : ∀ j, 0 < ρ j) (ε : L → Fin m → ℝ) (φ : L → ℂ) {T : ℝ} (T0 : 0 ≤ T) {η : ℝ} (η0 : 0 < η) :
    ∀ᶠ n in atTop, ∀ᶠ N in atTop, ∀ᶠ Λ in atTop, ∀ᶠ c in atTop,
      ‖evolve hb N Λ ρ T n ε c (beside φ (into (states α ν c))) - beside (after ε (fun j => proper α ν (ρ j) T) φ) (into (states α ν c))‖ ≤ η * ‖states α ν c‖ := by
  let K := ∑ l, ‖φ l‖
  have K0 : 0 ≤ K := Finset.sum_nonneg fun l _ => norm_nonneg _
  have all : ∀ᶠ n in atTop, ∀ l, ∀ᶠ N in atTop, ∀ᶠ Λ in atTop, ∀ᶠ c in atTop, ‖journey hb N Λ ρ T n (ε l) c (into (states α ν c)) - Complex.exp (-Complex.I * (∑ j, ε l j * proper α ν (ρ j) T : ℝ)) • into (states α ν c)‖ ≤ η / (K + 1) * ‖states α ν c‖ :=
    eventually_all.mpr fun l => journey_near α0 ν0 hb ρ0 (ε l) T0 (by positivity)
  filter_upwards [all] with n h
  filter_upwards [eventually_all.mpr h] with N h
  filter_upwards [eventually_all.mpr h] with Λ h
  filter_upwards [eventually_all.mpr h] with c h
  refine (world_norm _).trans ?_
  have one : ∀ l, ‖(evolve hb N Λ ρ T n ε c (beside φ (into (states α ν c))) - beside (after ε (fun j => proper α ν (ρ j) T) φ) (into (states α ν c))) l‖ ≤ ‖φ l‖ * (η / (K + 1) * ‖states α ν c‖) := fun l => by
    have lin : ∀ (l' : List (ℕ × Fin m)) (k : ℂ) (v : Space), run (fun i : ℕ × Fin m => rate hb N Λ (ρ i.2, T * i.1 / n)) (fun i => T / n * ε l i.2) l' c (k • v) = k • run (fun i : ℕ × Fin m => rate hb N Λ (ρ i.2, T * i.1 / n)) (fun i => T / n * ε l i.2) l' c v := fun l' k v => by
      induction l' with
      | nil => rfl
      | cons i l' ih => exact (congrArg _ ih).trans (map_smul _ _ _)
    show ‖journey hb N Λ ρ T n (ε l) c (φ l • into (states α ν c)) - (Complex.exp _ * φ l) • into (states α ν c)‖ ≤ _
    rw [journey, lin, mul_comm, ← smul_smul, ← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_left (h l) (norm_nonneg _)
  refine (Finset.sum_le_sum fun l _ => one l).trans ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  show K * (η / (K + 1)) ≤ η
  rw [show K * (η / (K + 1)) = η * (K / (K + 1)) by ring]
  exact mul_le_of_le_one_right η0.le ((div_le_one (by positivity)).mpr (by linarith))

/-- The proper time goes on with the rate in the metric. -/
theorem proper_rate {ρ : ℝ} (ρ0 : 0 < ρ) (T : ℝ) : HasDerivAt (proper α ν ρ) (swift α ν ρ T) T := by
  have c := swift_continuous α0 ν0 ρ0
  rw [show proper α ν ρ = fun T => ∫ t in (0 : ℝ)..T, swift α ν ρ t from funext (proper_swift ρ)]
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem proper_up {ρ : ℝ} (ρ0 : 0 < ρ) : StrictMono (proper α ν ρ) := strictMono_of_hasDerivAt_pos (proper_rate α0 ν0 ρ0) fun _ => Real.exp_pos _

/-- **Two clocks can be compared without the time `T`.** What the second clock shows is a function of what the first one shows, and this function comes from the metric alone. -/
theorem compare {ρ ρ' : ℝ} (ρ0 : 0 < ρ) : ∃ F : ℝ → ℝ, ∀ T, F (proper α ν ρ T) = proper α ν ρ' T :=
  ⟨fun s => proper α ν ρ' (Function.invFun (proper α ν ρ) s), fun T => congrArg _ (Function.leftInverse_invFun (proper_up α0 ν0 ρ0).injective T)⟩
end state

#print axioms root_rate
#print axioms swift_continuous
#print axioms proper_swift
#print axioms order_sum
#print axioms evolve_keeps
#print axioms world_norm
#print axioms journey_near
#print axioms clocks_show
#print axioms proper_rate
#print axioms proper_up
#print axioms compare
end Proper
