import Capped
import Impartial
import Stationary

/- **One total energy, and a state with a sharp value of it.** The whole is made of the waves and the clocks. Its energy is the energy of the waves plus the energy of each clock times the rate at its place. This one operator drives everything, and no time occurs in it. The file shows that there are states of the whole on which the total energy acts like a number, up to a rest that is as small as one likes. In such a state nothing changes, and no moment is special. The joint readings of its clocks lie on the curve of the proper times of a spacetime that solves Einstein's equations, with a probability as near to one as one likes. So each joint reading belongs to a moment, and the geometry at other places has the value that Einstein's equations give for this moment. -/
namespace Total
open Swaps hiding turn
open Mirror Weave Entries Glide Evolve Faithful Regained Adjoined Paced Applied Clocks Proper Definite Readings Superposed Chosen Dials Untimed Joined Stilled Capped Impartial
open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

section side
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {L : Type*} [Fintype L]

/-- Several motions next to each other, one for each value of the energies of the clocks. -/
noncomputable def side (U : L → Motion V) : Motion (PiLp 2 fun _ : L => V) where
  go t :=
    { toFun := fun Ψ => WithLp.toLp 2 fun l => (U l).go t (Ψ l)
      map_add' := fun Ψ Φ => by ext l; exact map_add _ _ _
      map_smul' := fun k Ψ => by ext l; exact map_smul _ _ _
      norm_map' := fun Ψ => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun l _ => congrArg (· ^ 2) (((U l).go t).norm_map _) }
  zero Ψ := by ext l; exact (U l).zero _
  add s t Ψ := by ext l; exact (U l).add s t _
  flows Ψ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => (U l).flows (Ψ l))
end side

section law
variable {m : ℕ} {b : ℝ} (hb : 1 / 2 < b)

/-- The energy of the clocks, if the clock `j` has the energy `ε j`: each energy counts in the time at the place of its clock. -/
noncomputable def load (ε : Fin m → ℝ) (N : ℕ) (Λ Q : ℝ) (ρ : Fin m → ℝ) (c : ℝ) : Space →L[ℂ] Space := ∑ j, (ε j : ℂ) • pointer hb N Λ Q (ρ j) c

theorem load_self (ε : Fin m → ℝ) (N : ℕ) (Λ Q : ℝ) (ρ : Fin m → ℝ) (c : ℝ) : IsSelfAdjoint (load hb ε N Λ Q ρ c) :=
  Finset.sum_induction _ IsSelfAdjoint (fun _ _ => IsSelfAdjoint.add) (IsSelfAdjoint.zero _) fun j _ => IsSelfAdjoint.smul (show IsSelfAdjoint ((ε j : ℝ) : ℂ) from Complex.conj_ofReal _) (cap_self Q _)

variable {L : Type*} [Fintype L]

/-- **The motion of the whole**, waves and clocks. -/
noncomputable def whole (ε : L → Fin m → ℝ) (N : ℕ) (Λ Q : ℝ) (ρ : Fin m → ℝ) (c : ℝ) : Motion (World L) := side fun l => (waves c).join (load hb (ε l) N Λ Q ρ c) (load_self hb (ε l) N Λ Q ρ c)

/-- **The total energy**: the energy of the waves, and for each clock its energy times the rate at its place. -/
noncomputable def total (ε : L → Fin m → ℝ) (N : ℕ) (Λ Q : ℝ) (ρ : Fin m → ℝ) (c : ℝ) (q : L → Waves) : World L := WithLp.toLp 2 fun l => (c : ℂ) • energy (q l) + ∑ j, (ε l j : ℂ) • pointer hb N Λ Q (ρ j) c (into (q l))

/-- **The motion of the whole is driven by the total energy.** -/
theorem whole_energy (ε : L → Fin m → ℝ) (N : ℕ) (Λ Q : ℝ) (ρ : Fin m → ℝ) (c : ℝ) (q : L → Waves) : HasDerivAt (fun t => (whole hb ε N Λ Q ρ c).go t (WithLp.toLp 2 fun l => into (q l))) (-Complex.I • total hb ε N Λ Q ρ c q) 0 := by
  have one : ∀ l, HasDerivAt (fun t => ((waves c).join (load hb (ε l) N Λ Q ρ c) (load_self hb (ε l) N Λ Q ρ c)).go t (into (q l))) (-Complex.I • ((c : ℂ) • energy (q l) + ∑ j, (ε l j : ℂ) • pointer hb N Λ Q (ρ j) c (into (q l)))) 0 := fun l => by
    have w : HasDerivAt (fun t => (waves c).go t (into (q l))) (-Complex.I • ((c : ℂ) • energy (q l))) 0 := by
      have a : HasDerivAt (fun t : ℝ => c * t) c 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
      have h := HasDerivAt.scomp (0 : ℝ) (g₁ := fun t => time t (into (q l))) (h := fun t : ℝ => c * t) (g₁' := -Complex.I • energy (q l)) (by show HasDerivAt _ _ (c * 0); rw [mul_zero]; exact moves (q l)) a
      refine h.congr_deriv ?_
      rw [← Complex.coe_smul, smul_comm]
    have h := (waves c).join_energy (load hb (ε l) N Λ Q ρ c) (load_self hb (ε l) N Λ Q ρ c) w
    refine h.congr_deriv ?_
    simp only [load, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  rw [hasDerivAt_iff_tendsto_slope]
  have all := tendsto_pi_nhds.mpr fun l => hasDerivAt_iff_tendsto_slope.mp (one l)
  exact ((PiLp.continuous_toLp 2 fun _ : L => Space).tendsto _).comp all
end law

section state
variable {u : ℝ → Waves} {M : Bool → Bool → ℝ → ℂ} {E : ℝ} {H γ : ℝ → ℝ → ℝ} (g : Known u M E H γ) {m : ℕ} {b : ℝ} (hb : 1 / 2 < b) {ρ : Fin m → ℝ} (ρ0 : ∀ j, 0 < ρ j) {L : Type*} [Fintype L]
include g ρ0

/-- **The clocks show the proper time under the total energy.** This holds evenly for all times until `T`. The waves go on by themselves. -/
theorem whole_near (ε : L → Fin m → ℝ) (φ : L → ℂ) {T Q : ℝ} (T0 : 0 ≤ T) (hQ : ∀ j, ∀ s ∈ Set.Icc 0 T, swift H γ (ρ j) s ≤ Q) {η : ℝ} (η0 : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ Λ : ℕ in atTop, ∀ᶠ c in atTop, ∀ t ∈ Set.Icc 0 T,
      ‖(whole hb ε N Λ Q ρ c).go t (beside φ (unit u c)) - beside (after ε (fun j => proper H γ (ρ j) t) φ) (time (c * t) (unit u c))‖ ≤ η := by
  let κ := ∑ l, ‖φ l‖
  have κ0 : 0 ≤ κ := Finset.sum_nonneg fun l _ => norm_nonneg _
  let A := 1 + ∑ l, ∑ j, |ε l j|
  have A0 : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
  let e := η / (κ + 1)
  have e0 : 0 < e := by positivity
  let η' := e ^ 2 / (2 * A)
  have η1 : 0 < η' := by positivity
  filter_upwards [eventually_all.mpr fun j => along hb g (ρ0 j) T0 (hQ j) η1] with N h
  filter_upwards [eventually_all.mpr h] with Λ h
  filter_upwards [eventually_all.mpr h, unit_norm g.there] with c h one t ht
  have cs : ∀ j, Continuous (swift H γ (ρ j)) := fun j => swift_continuous (g.smooth (ρ0 j))
  set v := unit u c
  have single : ∀ l, ‖((waves c).join (load hb (ε l) N Λ Q ρ c) (load_self hb (ε l) N Λ Q ρ c)).go t v - Complex.exp (-Complex.I * (∑ j, ε l j * proper H γ (ρ j) t : ℝ)) • time (c * t) v‖ ≤ e := fun l => by
    have cr : Continuous fun s => ∑ j, ε l j * swift H γ (ρ j) s := continuous_finset_sum _ fun j _ => continuous_const.mul (cs j)
    have p := (waves c).join_phase (load hb (ε l) N Λ Q ρ c) (load_self hb (ε l) N Λ Q ρ c) (r := fun s => ∑ j, ε l j * swift H γ (ρ j) s) (θ := fun s => ∑ j, ε l j * proper H γ (ρ j) s) cr
      (fun s => HasDerivAt.fun_sum fun j _ => (proper_rate (g.smooth (ρ0 j)) s).const_mul _) (by simp only [proper_start, mul_zero, Finset.sum_const_zero]) v ht.1
    rw [one, mul_one] at p
    have cd : ∀ j, Continuous fun s => ‖(waves c).seen (pointer hb N Λ Q (ρ j) c) s v - (swift H γ (ρ j) s : ℂ) • v‖ := fun j => (((waves c).seen_flows _ continuous_const).sub ((Complex.continuous_ofReal.comp (cs j)).smul continuous_const)).norm
    have i : ∫ s in (0 : ℝ)..t, ‖(waves c).seen (load hb (ε l) N Λ Q ρ c) s v - ((∑ j, ε l j * swift H γ (ρ j) s : ℝ) : ℂ) • v‖ ≤ A * η' := by
      have c1 : Continuous fun s => ‖(waves c).seen (load hb (ε l) N Λ Q ρ c) s v - ((∑ j, ε l j * swift H γ (ρ j) s : ℝ) : ℂ) • v‖ := (((waves c).seen_flows _ continuous_const).sub ((Complex.continuous_ofReal.comp cr).smul continuous_const)).norm
      have c2 : Continuous fun s => ∑ j, |ε l j| * ‖(waves c).seen (pointer hb N Λ Q (ρ j) c) s v - (swift H γ (ρ j) s : ℂ) • v‖ := continuous_finset_sum _ fun j _ => continuous_const.mul (cd j)
      refine (intervalIntegral.integral_mono_on ht.1 (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _) fun s _ => ?_).trans ?_
      · have e : (waves c).seen (load hb (ε l) N Λ Q ρ c) s v - ((∑ j, ε l j * swift H γ (ρ j) s : ℝ) : ℂ) • v = ∑ j, (ε l j : ℂ) • ((waves c).seen (pointer hb N Λ Q (ρ j) c) s v - (swift H γ (ρ j) s : ℂ) • v) := by
          simp only [Motion.seen, load, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, smul_smul]
        rw [e]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      · rw [intervalIntegral.integral_finset_sum fun j _ => (continuous_const.mul (cd j)).intervalIntegrable _ _]
        have each : ∀ j ∈ Finset.univ, ∫ s in (0 : ℝ)..t, |ε l j| * ‖(waves c).seen (pointer hb N Λ Q (ρ j) c) s v - (swift H γ (ρ j) s : ℂ) • v‖ ≤ |ε l j| * η' := fun j _ => by
          rw [intervalIntegral.integral_const_mul]
          refine mul_le_mul_of_nonneg_left (le_trans ?_ (h j)) (abs_nonneg _)
          exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (Eventually.of_forall fun s => norm_nonneg _) ((cd j).intervalIntegrable _ _)
        refine (Finset.sum_le_sum each).trans ?_
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ η1.le
        have := Finset.single_le_sum (f := fun l => ∑ j, |ε l j|) (fun l _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ l)
        show _ ≤ 1 + _
        linarith
    refine (sq_le_sq₀ (norm_nonneg _) e0.le).mp (p.trans ?_)
    calc 2 * ∫ s in (0 : ℝ)..t, _ ≤ 2 * (A * η') := mul_le_mul_of_nonneg_left i (by norm_num)
      _ = e ^ 2 := by simp only [η']; field_simp
  refine (world_norm _).trans ?_
  have parts : ∀ l, ‖((whole hb ε N Λ Q ρ c).go t (beside φ v) - beside (after ε (fun j => proper H γ (ρ j) t) φ) (time (c * t) v)) l‖ ≤ ‖φ l‖ * e := fun l => by
    show ‖((waves c).join (load hb (ε l) N Λ Q ρ c) (load_self hb (ε l) N Λ Q ρ c)).go t (φ l • v) - (Complex.exp _ * φ l) • time (c * t) v‖ ≤ _
    rw [map_smul, mul_comm, ← smul_smul, ← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_left (single l) (norm_nonneg _)
  refine (Finset.sum_le_sum fun l _ => parts l).trans ?_
  rw [← Finset.sum_mul]
  show κ * (η / (κ + 1)) ≤ η
  rw [show κ * (η / (κ + 1)) = η * (κ / (κ + 1)) by ring]
  exact mul_le_of_le_one_right η0.le ((div_le_one (by positivity)).mpr (by linarith))
end state

section gap
variable {m K : ℕ}

/-- For each joint reading `d` of the clocks: how far the observable `R` of the geometry is from the number `a d`. -/
noncomputable def gap (R : Space →L[ℂ] Space) (a : (Fin m → Fin K) → ℝ) : World (Fin m → Fin K) →ₗ[ℂ] World (Fin m → Fin K) where
  toFun Ψ := WithLp.toLp 2 fun d => R (dial Ψ d) - (a d : ℂ) • dial Ψ d
  map_add' Ψ Φ := by
    ext d
    show R (dial (Ψ + Φ) d) - (a d : ℂ) • dial (Ψ + Φ) d = (R (dial Ψ d) - (a d : ℂ) • dial Ψ d) + (R (dial Φ d) - (a d : ℂ) • dial Φ d)
    rw [map_add, PiLp.add_apply, map_add, smul_add]
    abel
  map_smul' z Ψ := by
    ext d
    show R (dial (z • Ψ) d) - (a d : ℂ) • dial (z • Ψ) d = z • (R (dial Ψ d) - (a d : ℂ) • dial Ψ d)
    rw [map_smul, PiLp.smul_apply, map_smul, smul_sub, smul_comm z]

theorem gap_sq (R : Space →L[ℂ] Space) (a : (Fin m → Fin K) → ℝ) (Ψ : World (Fin m → Fin K)) : ‖gap R a Ψ‖ ^ 2 = ∑ d, ‖R (dial Ψ d) - (a d : ℂ) • dial Ψ d‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _

theorem gap_le (K0 : 0 < K) {Q : ℝ} {R : Space →L[ℂ] Space} (hR : ‖R‖ ≤ Q) {a : (Fin m → Fin K) → ℝ} (ha : ∀ d, |a d| ≤ Q) (Ψ : World (Fin m → Fin K)) : ‖gap R a Ψ‖ ≤ 2 * Q * ‖Ψ‖ := by
  have Q0 : 0 ≤ Q := (norm_nonneg _).trans hR
  rw [← dial_norm K0 Ψ, ← sq_le_sq₀ (norm_nonneg _) (by positivity), gap_sq, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  linarith [R.le_of_opNorm_le hR (dial Ψ d), mul_le_mul_of_nonneg_right (ha d) (norm_nonneg (dial Ψ d))]

/-- If the hands show a point, and the observable is nearly sharp there, the gap is small. -/
theorem gap_hands (K0 : 0 < K) (R : Space →L[ℂ] Space) {a : (Fin m → Fin K) → ℝ} {x e Q : ℝ} {D : Set (Fin m → Fin K)} (h1 : ∀ d ∈ D, |a d - x| ≤ e) (h2 : ∀ d, |a d - x| ≤ Q) (t : Fin m → ℝ) {w : Space} (w1 : ‖w‖ = 1) : ‖gap R a (hands K t w)‖ ^ 2 ≤ 2 * ‖R w - (x : ℂ) • w‖ ^ 2 + 2 * (e ^ 2 + Q ^ 2 * ‖out D (hands K t w)‖ ^ 2) := by
  classical
  have n : ∑ d, ‖dial (hands K t w) d‖ ^ 2 = 1 := by rw [← PiLp.norm_sq_eq_of_L2, dial_norm K0, hands_norm K0, w1, one_pow]
  have one : ∀ d, ‖R (dial (hands K t w) d) - (a d : ℂ) • dial (hands K t w) d‖ ^ 2 ≤ ‖dial (hands K t w) d‖ ^ 2 * (2 * ‖R w - (x : ℂ) • w‖ ^ 2 + 2 * e ^ 2) + 2 * Q ^ 2 * (if d ∉ D then ‖dial (hands K t w) d‖ ^ 2 else 0) := fun d => by
    rw [hands_dial]
    set p := ∏ j, hand K (d j / K - t j)
    have q : R (p • w) - (a d : ℂ) • p • w = p • ((R w - (x : ℂ) • w) + ((x - a d : ℝ) : ℂ) • w) := by
      rw [map_smul, smul_comm _ p, ← smul_sub]
      congr 1
      push_cast; rw [sub_smul]; abel
    rw [q, norm_smul, norm_smul, w1, mul_one, mul_pow]
    have s : ‖(R w - (x : ℂ) • w) + ((x - a d : ℝ) : ℂ) • w‖ ^ 2 ≤ 2 * ‖R w - (x : ℂ) • w‖ ^ 2 + 2 * |a d - x| ^ 2 := by
      have h := norm_add_le (R w - (x : ℂ) • w) (((x - a d : ℝ) : ℂ) • w)
      rw [norm_smul, w1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h
      refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
      nlinarith [sq_nonneg (‖R w - (x : ℂ) • w‖ - |a d - x|)]
    have r : |a d - x| ^ 2 ≤ e ^ 2 + if d ∉ D then Q ^ 2 else 0 := by
      split_ifs with h
      · rw [add_zero]
        exact pow_le_pow_left₀ (abs_nonneg _) (h1 d h) 2
      · exact (pow_le_pow_left₀ (abs_nonneg _) (h2 d) 2).trans (le_add_of_nonneg_left (sq_nonneg _))
    have p0 := sq_nonneg ‖p‖
    calc ‖p‖ ^ 2 * _ ≤ ‖p‖ ^ 2 * (2 * ‖R w - (x : ℂ) • w‖ ^ 2 + 2 * (e ^ 2 + if d ∉ D then Q ^ 2 else 0)) := mul_le_mul_of_nonneg_left (by linarith) p0
      _ = _ := by split_ifs <;> ring
  rw [gap_sq]
  refine (Finset.sum_le_sum fun d _ => one d).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, n, ← Finset.mul_sum, out_sq, Finset.sum_filter]
  ring
end gap

section moment
variable {H γ : ℝ → ℝ → ℝ}

/-- **The clock tells the moment.** If the clock shows nearly the same at two moments, the moments are near to each other. -/
theorem tells_moment {ρ : ℝ} (h : Continuous fun τ => H τ ρ + γ τ ρ) {T e : ℝ} (T0 : 0 ≤ T) (e0 : 0 < e) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T, |proper H γ ρ t' - proper H γ ρ t| ≤ 2 * δ → |t' - t| ≤ e := by
  have c := swift_continuous h
  obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := 0) (b := T)).exists_isMinOn (Set.nonempty_Icc.mpr T0) c.continuousOn
  set μ := swift H γ ρ x
  have μ0 : 0 < μ := Real.exp_pos _
  have low : ∀ a ∈ Set.Icc 0 T, ∀ b ∈ Set.Icc 0 T, a ≤ b → μ * (b - a) ≤ proper H γ ρ b - proper H γ ρ a := fun a ha b hb ab => by
    rw [proper, proper, intervalIntegral.integral_interval_sub_left (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
    have i := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => μ) ab intervalIntegrable_const (c.intervalIntegrable a b) fun s hs => hx (Set.mem_Icc.mpr ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩)
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at i
  filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds (by positivity : 0 < μ * e / 2))] with δ hδ t ht t' ht' near
  have hδ' : 2 * δ ≤ μ * e := by have : δ ≤ μ * e / 2 := hδ; linarith
  have k : μ * |t' - t| ≤ μ * e := by
    rcases le_total t t' with o | o
    · rw [abs_of_nonneg (by linarith)]
      exact ((low t ht t' ht' o).trans (le_abs_self _)).trans (near.trans hδ')
    · rw [abs_of_nonpos (by linarith), neg_sub]
      rw [abs_sub_comm] at near
      exact ((low t' ht' t ht o).trans (le_abs_self _)).trans (near.trans hδ')
  exact le_of_mul_le_mul_left k μ0
end moment

section result
variable {m : ℕ} {b : ℝ} (hb : 1 / 2 < b) {ρ : Fin m → ℝ} {I : Type*} [Fintype I]

/-- **What it means that the whole rests, and that its clocks tell the time of a geometry.** The index `k` stands for a spacetime. The curve `s k` has the proper times of all clocks for each moment, and `r k i` has the rate at the place `σ i` for each moment. Give any small numbers `κ`, `η` and `δ`, and any length `τ`. For clocks with many marks, many rows, a high bound and large scales there is one total energy for all `k`. For each `k` there is a state `Φ` of the whole, of length one, on which the total energy acts like a number up to `κ`. And there is a function that gives a moment for each joint reading of the clocks, such that the following holds in the state `Φ`.

* With a probability of at least `1 - η` the clocks show the proper times that belong to this moment, up to `δ`.
* No moment is special: the probability that the moment lies in a given stretch of the length `2 * τ` is at most `η`.
* The rate at each of the places `σ i`, as an operator of the geometry, differs from its value at this moment by at most `η` in the mean of the square. -/
def Rests {S : Type*} (ρ : Fin m → ℝ) (σ : I → ℝ) (s : S → ℝ → Fin m → ℝ) (r : S → I → ℝ → ℝ) : Prop :=
  ∀ {κ η δ τ : ℝ}, 0 < κ → 0 < η → 0 < δ → 0 ≤ τ → ∃ P, 0 < P ∧ ∃ Q : ℝ, ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ᶠ Λ : ℕ in atTop, ∀ᶠ c in atTop, ∀ k, ∃ Φ : World (Fin m → Fin K), ‖Φ‖ = 1 ∧
    Still (whole hb (ladder K P) N Λ Q ρ c) κ Φ ∧ ∃ moment : (Fin m → Fin K) → ℝ, (∀ d, 0 ≤ moment d) ∧ 1 - η ≤ chance {d | d ∈ near K P (s k (moment d)) δ} Φ ∧
      (∀ t, chance {d | |moment d - t| ≤ τ} Φ ≤ η) ∧ ∀ i, ∑ d, ‖pointer hb N Λ Q (σ i) c (dial Φ d) - (r k i (moment d) : ℂ) • dial Φ d‖ ^ 2 ≤ η

/-- The same for given errors, with one more property. For a pair of spacetimes with `A k k'` the readings of the clocks in the state for `k` are not those of any moment of the spacetime `k'`, not even nearly. -/
def Found {S : Type*} (A : S → S → Prop) (κ η δ τ : ℝ) (ρ : Fin m → ℝ) (σ : I → ℝ) (s : S → ℝ → Fin m → ℝ) (r : S → I → ℝ → ℝ) : Prop :=
  ∃ P, 0 < P ∧ ∃ Q : ℝ, ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ᶠ Λ : ℕ in atTop, ∀ᶠ c in atTop, ∀ k, ∃ Φ : World (Fin m → Fin K), ‖Φ‖ = 1 ∧
    Still (whole hb (ladder K P) N Λ Q ρ c) κ Φ ∧ ∃ moment : (Fin m → Fin K) → ℝ, (∀ d, 0 ≤ moment d) ∧ 1 - η ≤ chance {d | d ∈ near K P (s k (moment d)) δ ∧ ∀ k', A k k' → ∀ t, 0 ≤ t → d ∉ near K P (s k' t) δ} Φ ∧
      (∀ t, chance {d | |moment d - t| ≤ τ} Φ ≤ η) ∧ ∀ i, ∑ d, ‖pointer hb N Λ Q (σ i) c (dial Φ d) - (r k i (moment d) : ℂ) • dial Φ d‖ ^ 2 ≤ η

omit [Fintype I] in
theorem plain {S : Type*} {A : S → S → Prop} {κ η δ τ : ℝ} {σ : I → ℝ} {s : S → ℝ → Fin m → ℝ} {r : S → I → ℝ → ℝ} (h : Found hb A κ η δ τ ρ σ s r) : ∃ P, 0 < P ∧ ∃ Q : ℝ, ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ᶠ Λ : ℕ in atTop, ∀ᶠ c in atTop, ∀ k, ∃ Φ : World (Fin m → Fin K), ‖Φ‖ = 1 ∧
    Still (whole hb (ladder K P) N Λ Q ρ c) κ Φ ∧ ∃ moment : (Fin m → Fin K) → ℝ, (∀ d, 0 ≤ moment d) ∧ 1 - η ≤ chance {d | d ∈ near K P (s k (moment d)) δ} Φ ∧
      (∀ t, chance {d | |moment d - t| ≤ τ} Φ ≤ η) ∧ ∀ i, ∑ d, ‖pointer hb N Λ Q (σ i) c (dial Φ d) - (r k i (moment d) : ℂ) • dial Φ d‖ ^ 2 ≤ η := by
  obtain ⟨P, P0, Q, h⟩ := h
  refine ⟨P, P0, Q, h.mono fun K h => h.mono fun N h => h.mono fun Λ h => h.mono fun c h k => ?_⟩
  obtain ⟨Φ, Φ1, st, mo, m0, o, im, ga⟩ := h k
  exact ⟨Φ, Φ1, st, mo, m0, o.trans (chance_mono _ _ (fun d hd => hd.1) Φ), im, ga⟩

/-- Clocks with their hands at `s` show `s`. -/
theorem hands_show {K : ℕ} (K0 : 0 < K) {P δ : ℝ} (δ0 : 0 < δ) (δP : 4 * δ ≤ P) {s : Fin m → ℝ} (s0 : ∀ j, 0 ≤ s j) (sP : ∀ j, 2 * s j ≤ P) (v : Space) {D : Set (Fin m → Fin K)} (hD : near K P s δ ⊆ D) : ‖out D (hands K (fun j => 1 / 4 + s j / P) v)‖ ^ 2 ≤ m / (4 * (δ / P) ^ 2 * K) * ‖v‖ ^ 2 := by
  have P0 : 0 < P := by linarith
  have r1 : δ / P ≤ 1 / 4 := by rw [div_le_iff₀ P0]; linarith
  have t0 : ∀ j, 0 ≤ s j / P := fun j => div_nonneg (s0 j) P0.le
  have t1 : ∀ j, s j / P ≤ 1 / 2 := fun j => by rw [div_le_iff₀ P0]; linarith [sP j]
  refine hands_out (t := fun j => 1 / 4 + s j / P) K0 (by positivity : 0 < δ / P) (fun j => by linarith [t0 j]) (fun j => by linarith [t1 j]) v fun d hd => hD fun j => ?_
  have h := hd j
  have q : reading K P (d j) - s j = P * ((d j : ℝ) / K - (1 / 4 + s j / P)) := by rw [reading]; field_simp; ring
  rw [q, abs_mul, abs_of_pos P0]
  calc P * |(d j : ℝ) / K - (1 / 4 + s j / P)| ≤ P * (δ / P) := mul_le_mul_of_nonneg_left h P0.le
    _ = δ := mul_div_cancel₀ _ P0.ne'

/-- How well the rate agrees with its value at the moment that the clocks show, near a state with sharp clocks. -/
theorem gap_along {K : ℕ} (K0 : 0 < K) {R : Space →L[ℂ] Space} {a : (Fin m → Fin K) → ℝ} {Q e e₁ h x : ℝ} {D : Set (Fin m → Fin K)} {Ψ : World (Fin m → Fin K)} {t : Fin m → ℝ} {w : Space} (hR : ‖R‖ ≤ Q) (aQ : ∀ d, 0 ≤ a d ∧ a d ≤ Q) (st : 0 ≤ x ∧ x ≤ Q)
    (hD : ∀ d ∈ D, |a d - x| ≤ e₁) (w1 : ‖w‖ = 1) (hh : ‖R w - (x : ℂ) • w‖ = h) (oy : ‖out D (hands K t w)‖ ≤ e) (n : ‖Ψ - hands K t w‖ ≤ e) : ‖gap R a Ψ‖ ^ 2 ≤ 8 * Q * h + (4 * e₁ ^ 2 + 12 * Q ^ 2 * e ^ 2) := by
  have Q0 : 0 ≤ Q := st.1.trans st.2
  have h2 : h ≤ 2 * Q := by
    rw [← hh]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg st.1, w1, mul_one]
    have := R.le_of_opNorm_le hR w
    rw [w1, mul_one] at this
    linarith [st.2]
  have h3 : 0 ≤ h := hh ▸ norm_nonneg _
  have gy := gap_hands K0 R (a := a) (x := x) (e := e₁) (Q := Q) (D := D) hD (fun d => abs_le.mpr ⟨by linarith [(aQ d).1, st.2], by linarith [(aQ d).2, st.1]⟩) t w1
  rw [hh] at gy
  have oy' := pow_le_pow_left₀ (norm_nonneg _) oy 2
  have gy' : ‖gap R a (hands K t w)‖ ^ 2 ≤ 4 * Q * h + 2 * (e₁ ^ 2 + Q ^ 2 * e ^ 2) := by
    refine gy.trans (add_le_add (by nlinarith) ?_)
    have := mul_le_mul_of_nonneg_left oy' (sq_nonneg Q)
    linarith
  have tri : ‖gap R a Ψ‖ ≤ ‖gap R a (hands K t w)‖ + 2 * Q * e := by
    have s : gap R a Ψ = gap R a (hands K t w) + gap R a (Ψ - hands K t w) := by rw [← map_add, add_sub_cancel]
    rw [s]
    have g := gap_le K0 hR (fun d => by rw [abs_of_nonneg (aQ d).1]; exact (aQ d).2) (Ψ - hands K t w)
    exact (norm_add_le _ _).trans (by linarith [g.trans (mul_le_mul_of_nonneg_left n (by linarith : 0 ≤ 2 * Q))])
  refine (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans ?_
  nlinarith [sq_nonneg (‖gap R a (hands K t w)‖ - 2 * Q * e)]

/-- The numbers of the main theorem. -/
theorem budget {T Z Q h : ℝ} (T0 : 0 ≤ T) (TZ : T ≤ Z) (Q1 : 1 ≤ Q) (h1 : h ≤ 1 / (16 * Q)) : 8 * Q * h + T * (4 * (1 / (4 * (Z + 1))) ^ 2 + 12 * Q ^ 2 * (1 / (8 * Q * (Z + 1))) ^ 2) ≤ 1 ∧ T * (2 * (1 / (8 * Q * (Z + 1)))) ^ 2 ≤ 1 / 2 ∧ T * (2 * (1 / (2 * (Z + 1)) + 4 * (1 / (8 * Q * (Z + 1))))) ^ 2 ≤ 1 := by
  have Z0 : 0 ≤ Z := T0.trans TZ
  have a : 8 * Q * h ≤ 1 / 2 := by
    calc 8 * Q * h ≤ 8 * Q * (1 / (16 * Q)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 2 := by field_simp; norm_num
  have q : T / (Z + 1) ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (Z - 1)]
  have q0 : 0 ≤ T / (Z + 1) ^ 2 := by positivity
  have r : 1 / Q ≤ 1 := by rw [div_le_one (by positivity)]; exact Q1
  have r0 : 0 ≤ 1 / Q := by positivity
  have e1 : T * (4 * (1 / (4 * (Z + 1))) ^ 2 + 12 * Q ^ 2 * (1 / (8 * Q * (Z + 1))) ^ 2) = T / (Z + 1) ^ 2 * (7 / 16) := by field_simp; ring
  have e2 : T * (2 * (1 / (8 * Q * (Z + 1)))) ^ 2 = T / (Z + 1) ^ 2 * ((1 / Q) ^ 2 / 16) := by field_simp; ring
  have e3 : T * (2 * (1 / (2 * (Z + 1)) + 4 * (1 / (8 * Q * (Z + 1))))) ^ 2 = T / (Z + 1) ^ 2 * (1 + 1 / Q) ^ 2 := by field_simp; ring
  refine ⟨by rw [e1]; linarith, ?_, ?_⟩
  · rw [e2]
    have r2 : (1 / Q) ^ 2 / 16 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul q r2 (by positivity) (by norm_num)]
  · rw [e3]
    calc T / (Z + 1) ^ 2 * (1 + 1 / Q) ^ 2 ≤ 1 / 4 * 2 ^ 2 := mul_le_mul q (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity) (by norm_num)
      _ = 1 := by norm_num

/-- If the bound fails only in a set of moments that is not longer than one half, the sum over all moments is still small. -/
theorem mostly {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (U : Motion V) (O : V →L[ℂ] V) (x : V) {T C : ℝ} (T0 : 0 ≤ T) (hC : T * C ^ 2 ≤ 1 / 2) {B : Set ℝ} (mB : MeasurableSet B) (vB : volume B ≤ ENNReal.ofReal (1 / 2)) (one : ∀ t, ‖O (U.go t x)‖ ≤ 1) (bound : ∀ t ∈ Set.Icc 0 T, t ∉ B → ‖O (U.go t x)‖ ≤ C) :
    ∫ t in (0 : ℝ)..T, ‖O (U.go t x)‖ ^ 2 ≤ 1 := by
  have ib : IntervalIntegrable (B.indicator fun _ => (1 : ℝ)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T0]
    exact (integrableOn_const (by simp)).indicator mB
  have i := intervalIntegral.integral_mono_on (μ := volume) (g := fun t => C ^ 2 + B.indicator (fun _ => (1 : ℝ)) t) T0 (((O.continuous.comp (U.flows x)).norm.pow 2).intervalIntegrable 0 T) ((continuous_const.intervalIntegrable 0 T).add ib) fun t ht => by
    show ‖O (U.go t x)‖ ^ 2 ≤ C ^ 2 + B.indicator (fun _ => (1 : ℝ)) t
    by_cases h : t ∈ B
    · rw [Set.indicator_of_mem h]
      exact (pow_le_one₀ (norm_nonneg _) (one t)).trans (le_add_of_nonneg_left (sq_nonneg _))
    · rw [Set.indicator_of_notMem h, add_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) (bound t ht h) 2
  rw [intervalIntegral.integral_add intervalIntegrable_const ib, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at i
  have j : ∫ t in (0 : ℝ)..T, B.indicator (fun _ => (1 : ℝ)) t ≤ 1 / 2 := by
    rw [intervalIntegral.integral_of_le T0, integral_indicator mB, setIntegral_const, smul_eq_mul, mul_one]
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (le_trans ?_ vB)
    exact Measure.restrict_apply_le _ _
  exact i.trans (by linarith)

/-- **The state is found in a history with sharp clocks.** Here `N t` has the readings that belong to the moment `t`, and `a d` is the moment that belongs to the reading `d`. -/
theorem kept {K : ℕ} (K0 : 0 < K) (U : Motion (World (Fin m → Fin K))) {x : World (Fin m → Fin K)} (x1 : ‖x‖ = 1) {θ : ℝ → Fin m → ℝ} {w : ℝ → Space} (w1 : ∀ t, ‖w t‖ = 1) {κ η τ : ℝ} (κ0 : 0 < κ) (η0 : 0 < η) (τ0 : 0 ≤ τ) {n : ℕ} (hn : 8 / η < n) {T Z Q : ℝ}
    (hT : long (min κ (η / (16 * (4 * n * (τ + 1))))) (min η ((η / 8) ^ 2)) 1 (Fintype.card (Option (I ⊕ Fin n))) ≤ T) (T0 : 0 ≤ T) (hZ : T + 4 * n * (τ + 1) ≤ Z) (Q1 : 1 ≤ Q)
    (track : ∀ t ∈ Set.Icc 0 Z, ‖U.go t x - hands K (θ t) (w t)‖ ≤ 1 / (8 * Q * (Z + 1))) {N : ℝ → Set (Fin m → Fin K)} (aim : ∀ t ∈ Set.Icc 0 Z, ‖out (N t) (hands K (θ t) (w t))‖ ≤ 1 / (8 * Q * (Z + 1)))
    {a : (Fin m → Fin K) → ℝ} (ha : ∀ t ∈ Set.Icc 0 Z, ∀ d ∈ N t, |a d - t| ≤ 1 / (2 * (Z + 1))) {D : Set (Fin m → Fin K)} {B : Set ℝ} (mB : MeasurableSet B) (vB : volume B ≤ ENNReal.ofReal (1 / 2)) (hD : ∀ t ∈ Set.Icc 0 T, t ∉ B → N t ⊆ D)
    {R : I → Space →L[ℂ] Space} (hR : ∀ i, ‖R i‖ ≤ Q) {f : I → (Fin m → Fin K) → ℝ} (hf : ∀ i d, 0 ≤ f i d ∧ f i d ≤ Q) {r : I → ℝ → ℝ} (hr : ∀ i, ∀ t ∈ Set.Icc 0 T, 0 ≤ r i t ∧ r i t ≤ Q) (fr : ∀ i, ∀ t ∈ Set.Icc 0 T, ∀ d ∈ N t, |f i d - r i t| ≤ 1 / (4 * (Z + 1)))
    {h : I → ℝ → ℝ} (ch : ∀ i, Continuous (h i)) (hh : ∀ i, ∀ t ∈ Set.Icc 0 T, ‖R i (w t) - (r i t : ℂ) • w t‖ = h i t) (less : ∀ i, ∫ t in (0 : ℝ)..T, h i t ≤ 1 / (16 * Q)) :
    ∃ Φ : World (Fin m → Fin K), ‖Φ‖ = 1 ∧ Still U κ Φ ∧ ‖out D Φ‖ ^ 2 ≤ η ∧ (∀ z, chance {d | |a d - z| ≤ τ} Φ ≤ η) ∧ ∀ i, ‖gap (R i) (f i) Φ‖ ^ 2 ≤ η := by
  have N0 : (0 : ℝ) < n := (by positivity : 0 < 8 / η).trans hn
  have n0 : 0 < n := by exact_mod_cast N0
  have ℓ0 : 0 < τ + 1 := by linarith
  have S0 : 0 < 4 * n * (τ + 1) := by positivity
  have TZ : T ≤ Z := by linarith
  have Z0 : 0 ≤ Z := T0.trans TZ
  have inZ : ∀ t ∈ Set.Icc 0 T, t ∈ Set.Icc 0 Z := fun t ht => ⟨ht.1, ht.2.trans TZ⟩
  have y1 : ∀ t, ‖hands K (θ t) (w t)‖ = 1 := fun t => (hands_norm K0 _ _).trans (w1 t)
  let e := 1 / (8 * Q * (Z + 1))
  let ω := 1 / (2 * (Z + 1))
  have e0 : 0 ≤ e := by positivity
  have ω0 : 0 ≤ ω := by positivity
  have gapQ : ∀ i Ψ, ‖gap (R i) (f i) Ψ‖ ≤ 2 * Q * ‖Ψ‖ := fun i => gap_le K0 (hR i) fun d => by rw [abs_of_nonneg (hf i d).1]; exact (hf i d).2
  let A : World (Fin m → Fin K) →L[ℂ] World (Fin m → Fin K) := (out D).mkContinuous 1 fun Ψ => by rw [one_mul]; exact out_le K0 D Ψ
  let B : I → World (Fin m → Fin K) →L[ℂ] World (Fin m → Fin K) := fun i => (gap (R i) (f i)).mkContinuous (2 * Q) (gapQ i)
  have hA : ∫ t in (0 : ℝ)..T, ‖A (U.go t x)‖ ^ 2 ≤ 1 := by
    refine mostly U A x T0 (budget T0 TZ Q1 (h := 0) (by positivity)).2.1 mB vB (fun t => (out_le K0 D _).trans (((U.go t).norm_map x).trans x1).le) fun t ht tB => ?_
    show ‖out D (U.go t x)‖ ≤ _
    rw [← sub_add_cancel (U.go t x) (hands K (θ t) (w t)), map_add]
    have p := (out_le K0 D (U.go t x - hands K (θ t) (w t))).trans (track t (inZ t ht))
    have q := (out_mono (hD t ht tB) _).trans (aim t (inZ t ht))
    refine (norm_add_le _ _).trans ((add_le_add p q).trans_eq ?_)
    ring
  have hB : ∀ i, ∫ t in (0 : ℝ)..T, ‖B i (U.go t x)‖ ^ 2 ≤ 1 := fun i => by
    have i1 := intervalIntegral.integral_mono_on (μ := volume) (g := fun t => 8 * Q * h i t + (4 * (1 / (4 * (Z + 1))) ^ 2 + 12 * Q ^ 2 * e ^ 2)) T0 ((((B i).continuous.comp (U.flows x)).norm.pow 2).intervalIntegrable 0 T) (((continuous_const.mul (ch i)).add continuous_const).intervalIntegrable 0 T) fun t ht =>
      gap_along K0 (hR i) (hf i) (hr i t ht) (fr i t ht) (w1 t) (hh i t ht) (aim t (inZ t ht)) (track t (inZ t ht))
    rw [intervalIntegral.integral_add ((continuous_const.mul (ch i)).intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at i1
    exact i1.trans (budget T0 TZ Q1 (less i)).1
  have hC : ∀ k : Fin n, ∫ t in (0 : ℝ)..T, ‖turns U (spin K0 a ((k + 1) / (8 * n * (τ + 1)))) (4 * n * (τ + 1) / (k + 1)) (U.go t x)‖ ^ 2 ≤ 1 := fun k =>
    flat U _ x T0 (budget T0 TZ Q1 (h := 0) (by positivity)).2.2 fun t ht => spun U K0 y1 ω0 (by linarith) track aim ha k ht.1 (by linarith [ht.2])
  obtain ⟨Φ, Φ1, st, oA, oB, oC⟩ := still_parts U (lt_min κ0 (by positivity)) (lt_min η0 (by positivity)) hT A B _ x1 hA hB hC
  refine ⟨Φ, Φ1, still_up U st (min_le_left _ _), oA.trans (min_le_left _ _), fun z => ?_, fun i => (oB i).trans (min_le_left _ _)⟩
  have p := impartial U K0 Φ1 (κ := η / (16 * (4 * n * (τ + 1)))) (by positivity) (still_up U st (min_le_right _ _)) a n0 ℓ0 (by positivity : 0 ≤ η / 8) (fun k => (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ((oC k).trans (min_le_right _ _))) z
  refine (chance_mono _ _ (fun d (hd : |a d - z| ≤ τ) => show |a d - z| ≤ τ + 1 by linarith) Φ).trans (p.trans ?_)
  have q : 4 / (n : ℝ) ≤ η / 2 := by
    rw [div_lt_iff₀ η0] at hn
    rw [div_le_iff₀ N0]
    linarith
  have r' : η / (16 * (4 * n * (τ + 1))) * (4 * n * (τ + 1)) = η / 16 := by field_simp
  rw [r']
  linarith

variable {S : Type*} [Fintype S] {u : S → ℝ → Waves} {M : S → Bool → Bool → ℝ → ℂ} {E : S → ℝ} {H γ : S → ℝ → ℝ → ℝ} (g : ∀ k, Known (u k) (M k) (E k) (H k) (γ k)) (ρ0 : ∀ j, 0 < ρ j) (j₀ : Fin m) {σ : I → ℝ} (σ0 : ∀ i, 0 < σ i)
include g ρ0 j₀ σ0

/-- How long the history has to be. This does not depend on the clocks. -/
noncomputable def span (I : Type*) [Fintype I] (κ η τ : ℝ) : ℝ := max (long (min κ (η / (16 * (4 * (⌊8 / η⌋₊ + 1 : ℕ) * (τ + 1))))) (min η ((η / 8) ^ 2)) 1 (Fintype.card (Option (I ⊕ Fin (⌊8 / η⌋₊ + 1))))) 0

/-- **A sharp total energy, and the time of general relativity in it.** For each of the states of the geometry, each with a definite spacetime, there is a state of the whole with a sharp total energy. The total energy is the same operator for all of them. In this state no moment is special. The clocks together show the proper times of this spacetime for some moment, and the geometry at other places is the geometry of this spacetime at the same moment. -/
theorem found {A : S → S → Prop} {κ η δ τ : ℝ} (κ0 : 0 < κ) (η0 : 0 < η) (δ0 : 0 < δ) (τ0 : 0 ≤ τ) {B : S → Set ℝ} (mB : ∀ k, MeasurableSet (B k)) (vB : ∀ k, volume (B k) ≤ ENNReal.ofReal (1 / 2))
    (sep : ∀ k k', A k k' → ∀ t ∈ Set.Icc 0 (span I κ η τ), t ∉ B k → ∀ t', 0 ≤ t' → ∃ j, 2 * δ < |proper (H k) (γ k) (ρ j) t - proper (H k') (γ k') (ρ j) t'|) :
    Found hb A κ η δ τ ρ σ (fun k T j => proper (H k) (γ k) (ρ j) T) fun k i => swift (H k) (γ k) (σ i) := by
  classical
  let n := ⌊8 / η⌋₊ + 1
  have hn : 8 / η < n := by
    show 8 / η < ((⌊8 / η⌋₊ + 1 : ℕ) : ℝ)
    rw [Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  let T := span I κ η τ
  let Z := T + 4 * n * (τ + 1)
  have T0 : 0 ≤ T := le_max_right _ _
  have TZ : T ≤ Z := le_add_of_nonneg_right (by positivity)
  have Z0 : 0 ≤ Z := T0.trans TZ
  have top : ∀ (k : S) (r : ℝ), 0 < r → ∃ Q : ℝ, ∀ s ∈ Set.Icc 0 (Z + 1), swift (H k) (γ k) r s ≤ Q := fun k r r0 => by
    obtain ⟨Q, hQ⟩ := (isCompact_Icc (a := 0) (b := Z + 1)).exists_bound_of_continuousOn (swift_continuous ((g k).smooth r0)).continuousOn
    exact ⟨Q, fun s hs => (le_abs_self _).trans (hQ s hs)⟩
  choose Q₁ hQ₁ using fun x : S × Fin m => top x.1 (ρ x.2) (ρ0 x.2)
  choose Q₂ hQ₂ using fun x : S × I => top x.1 (σ x.2) (σ0 x.2)
  let Q := 1 + (∑ x, |Q₁ x| + ∑ x, |Q₂ x|)
  have p₁ : 0 ≤ ∑ x, |Q₁ x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have p₂ : 0 ≤ ∑ x, |Q₂ x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have Q1 : 1 ≤ Q := le_add_of_nonneg_right (add_nonneg p₁ p₂)
  have hQ : ∀ k j, ∀ s ∈ Set.Icc 0 Z, swift (H k) (γ k) (ρ j) s ≤ Q := fun k j s hs => by
    have a := hQ₁ (k, j) s ⟨hs.1, by linarith [hs.2]⟩
    have b := (le_abs_self _).trans (Finset.single_le_sum (f := fun x => |Q₁ x|) (fun x _ => abs_nonneg _) (Finset.mem_univ (k, j)))
    show _ ≤ 1 + _
    exact (a.trans b).trans (by linarith)
  have hQ' : ∀ k i, ∀ s ∈ Set.Icc 0 (Z + 1), swift (H k) (γ k) (σ i) s ≤ Q := fun k i s hs => by
    have a := hQ₂ (k, i) s hs
    have b := (le_abs_self _).trans (Finset.single_le_sum (f := fun x => |Q₂ x|) (fun x _ => abs_nonneg _) (Finset.mem_univ (k, i)))
    show _ ≤ 1 + _
    exact (a.trans b).trans (by linarith)
  have s0 : ∀ k j t, 0 ≤ t → 0 ≤ proper (H k) (γ k) (ρ j) t := fun k j t ht => proper_nonneg ((g k).smooth (ρ0 j)) ht
  -- moments that the clock cannot tell apart
  have close : ∀ᶠ δ' in 𝓝[>] (0 : ℝ), ∀ k, ∀ t ∈ Set.Icc 0 (Z + 1), ∀ t' ∈ Set.Icc 0 (Z + 1), |proper (H k) (γ k) (ρ j₀) t' - proper (H k) (γ k) (ρ j₀) t| ≤ 2 * δ' → |t' - t| ≤ 1 / (2 * (Z + 1)) ∧ ∀ i, |swift (H k) (γ k) (σ i) t' - swift (H k) (γ k) (σ i) t| ≤ 1 / (4 * (Z + 1)) := by
    refine eventually_all.mpr fun k => ?_
    have a := tells_moment ((g k).smooth (ρ0 j₀)) (T := Z + 1) (by linarith) (by positivity : 0 < 1 / (2 * (Z + 1)))
    have b : ∀ i, ∀ᶠ δ' in 𝓝[>] (0 : ℝ), ∀ t ∈ Set.Icc 0 (Z + 1), ∀ t' ∈ Set.Icc 0 (Z + 1), |proper (H k) (γ k) (ρ j₀) t' - proper (H k) (γ k) (ρ j₀) t| ≤ 2 * δ' → |swift (H k) (γ k) (σ i) t' - swift (H k) (γ k) (σ i) t| ≤ 1 / (4 * (Z + 1)) := fun i => by
      have uc := (isCompact_Icc (a := 0) (b := Z + 1)).uniformContinuousOn_of_continuous (swift_continuous ((g k).smooth (σ0 i))).continuousOn
      obtain ⟨ω, ω0, hω⟩ := Metric.uniformContinuousOn_iff_le.mp uc (1 / (4 * (Z + 1))) (by positivity)
      filter_upwards [tells_moment ((g k).smooth (ρ0 j₀)) (T := Z + 1) (by linarith) ω0] with δ' h t ht t' ht' n
      exact hω t' ht' t ht (h t ht t' ht' n)
    filter_upwards [a, eventually_all.mpr b] with δ' a b t ht t' ht' n using ⟨a t ht t' ht' n, fun i => b i t ht t' ht' n⟩
  obtain ⟨δ', close, δ'0, δ'δ⟩ := (close.and (Ioc_mem_nhdsGT δ0)).exists
  let P := 4 * δ' + ∑ x : S × Fin m, 2 * proper (H x.1) (γ x.1) (ρ x.2) Z
  have sum0 : 0 ≤ ∑ x : S × Fin m, 2 * proper (H x.1) (γ x.1) (ρ x.2) Z := Finset.sum_nonneg fun x _ => by linarith [s0 x.1 x.2 Z Z0]
  have δP : 4 * δ' ≤ P := le_add_of_nonneg_right sum0
  have sP : ∀ k j t, t ≤ Z → 2 * proper (H k) (γ k) (ρ j) t ≤ P := fun k j t ht => by
    have a := Finset.single_le_sum (f := fun x : S × Fin m => 2 * proper (H x.1) (γ x.1) (ρ x.2) Z) (fun x _ => by linarith [s0 x.1 x.2 Z Z0]) (Finset.mem_univ (k, j))
    have b := (proper_up ((g k).smooth (ρ0 j))).monotone ht
    show _ ≤ 4 * δ' + _
    linarith
  have P0 : 0 < P := by linarith
  refine ⟨P, P0, Q, ?_⟩
  let e := 1 / (8 * Q * (Z + 1))
  have e0 : 0 < e := by positivity
  have small : Tendsto (fun K : ℕ => m / (4 * (δ' / P) ^ 2) * (K : ℝ)⁻¹) atTop (𝓝 0) := by simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (m / (4 * (δ' / P) ^ 2))
  filter_upwards [small.eventually_le_const (by positivity : 0 < e ^ 2), eventually_gt_atTop 0] with K hK K0
  have near₁ := fun k => whole_near (g k) hb ρ0 (ladder K P) (ready K) Z0 (hQ k) e0
  have near₂ := fun x : S × I => along hb (g x.1) (σ0 x.2) T0 (fun s hs => hQ' x.1 x.2 s ⟨hs.1, by linarith [hs.2]⟩) (by positivity : 0 < 1 / (16 * Q))
  filter_upwards [eventually_all.mpr near₁, eventually_all.mpr near₂] with N near₁ near₂
  filter_upwards [eventually_all.mpr near₁, eventually_all.mpr near₂] with Λ near₁ near₂
  filter_upwards [eventually_all.mpr near₁, eventually_all.mpr near₂, eventually_all.mpr fun k => unit_norm (g k).there] with c near₁ near₂ one k
  -- the moment for a joint reading
  let some' := fun d : Fin m → Fin K => ∃ t ∈ Set.Icc 0 (Z + 1), d ∈ near K P (fun j => proper (H k) (γ k) (ρ j) t) δ'
  let moment : (Fin m → Fin K) → ℝ := fun d => if h : some' d then h.choose else 0
  have moment_in : ∀ d, moment d ∈ Set.Icc 0 (Z + 1) := fun d => by
    by_cases h : some' d
    · simp only [moment, dif_pos h]; exact h.choose_spec.1
    · simp only [moment, dif_neg h]; exact ⟨le_rfl, by linarith⟩
  have moment_at : ∀ t ∈ Set.Icc 0 Z, ∀ d ∈ near K P (fun j => proper (H k) (γ k) (ρ j) t) δ', d ∈ near K P (fun j => proper (H k) (γ k) (ρ j) (moment d)) δ' ∧ |moment d - t| ≤ 1 / (2 * (Z + 1)) ∧ ∀ i, |swift (H k) (γ k) (σ i) (moment d) - swift (H k) (γ k) (σ i) t| ≤ 1 / (4 * (Z + 1)) := fun t ht d hd => by
    have ht' : t ∈ Set.Icc 0 (Z + 1) := ⟨ht.1, by linarith [ht.2]⟩
    have h : some' d := ⟨t, ht', hd⟩
    have q : d ∈ near K P (fun j => proper (H k) (γ k) (ρ j) (moment d)) δ' := by
      simp only [moment, dif_pos h]; exact h.choose_spec.2
    refine ⟨q, close k t ht' _ (moment_in d) ?_⟩
    have a := hd j₀
    have b := q j₀
    rw [abs_sub_comm] at b
    calc _ = |(proper (H k) (γ k) (ρ j₀) (moment d) - reading K P (d j₀)) + (reading K P (d j₀) - proper (H k) (γ k) (ρ j₀) t)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  let v := unit (u k) c
  have w1 : ∀ t, ‖time (c * t) v‖ = 1 := fun t => ((time _).norm_map _).trans (one k)
  have start : ‖beside (ready (m := m) K) v‖ = 1 := by
    have h := moved K P (fun _ : Fin m => 0) v
    rw [show after (ladder K P) (fun _ : Fin m => 0) (ready K) = ready K from funext fun l => by simp [after]] at h
    rw [h, hands_norm K0, one k]
  have cs : ∀ i, Continuous (swift (H k) (γ k) (σ i)) := fun i => swift_continuous ((g k).smooth (σ0 i))
  obtain ⟨Φ, Φ1, st, o, im, ga⟩ := kept K0 (whole hb (ladder K P) N Λ Q ρ c) (x := beside (ready K) v) start (θ := fun t j => 1 / 4 + proper (H k) (γ k) (ρ j) t / P) (w := fun t => time (c * t) v) w1 κ0 η0 τ0 hn (le_max_left _ _ : _ ≤ T) T0 (le_refl Z) Q1
    (fun t ht => by have := near₁ k t ht; rwa [moved] at this) (N := fun t => near K P (fun j => proper (H k) (γ k) (ρ j) t) δ')
    (fun t ht => by
      have h := hands_show K0 δ'0 δP (fun j => s0 k j t ht.1) (fun j => sP k j t ht.2) (time (c * t) v) subset_rfl
      rw [w1 t, one_pow, mul_one] at h
      exact (sq_le_sq₀ (norm_nonneg _) e0.le).mp (h.trans (le_trans (le_of_eq (by rw [← div_div, div_eq_mul_inv _ (K : ℝ)])) hK)))
    (a := moment) (fun t ht d hd => (moment_at t ht d hd).2.1) (D := {d | d ∈ near K P (fun j => proper (H k) (γ k) (ρ j) (moment d)) δ ∧ ∀ k', A k k' → ∀ t, 0 ≤ t → d ∉ near K P (fun j => proper (H k') (γ k') (ρ j) t) δ}) (mB k) (vB k)
    (fun t ht tB d hd => ⟨fun j => ((moment_at t ⟨ht.1, ht.2.trans TZ⟩ d hd).1 j).trans δ'δ, fun k' o t' t0 no => by
      obtain ⟨j, hj⟩ := sep k k' o t ht tB t' t0
      have a : |proper (H k) (γ k) (ρ j) t - reading K P (d j)| ≤ δ' := by rw [abs_sub_comm]; exact hd j
      have b : |reading K P (d j) - proper (H k') (γ k') (ρ j) t'| ≤ δ := no j
      have c := abs_sub_le (proper (H k) (γ k) (ρ j) t) (reading K P (d j)) (proper (H k') (γ k') (ρ j) t')
      linarith⟩)
    (R := fun i => pointer hb N Λ Q (σ i) c) (fun i => cap_le (zero_le_one.trans Q1) _) (f := fun i d => swift (H k) (γ k) (σ i) (moment d)) (fun i d => ⟨(Real.exp_pos _).le, hQ' k i _ (moment_in d)⟩)
    (r := fun i => swift (H k) (γ k) (σ i)) (fun i t ht => ⟨(Real.exp_pos _).le, hQ' k i t ⟨ht.1, (ht.2.trans TZ).trans (le_add_of_nonneg_right zero_le_one)⟩⟩) (fun i t ht d hd => (moment_at t ⟨ht.1, ht.2.trans TZ⟩ d hd).2.2 i)
    (h := fun i t => ‖(waves c).seen (pointer hb N Λ Q (σ i) c) t v - (swift (H k) (γ k) (σ i) t : ℂ) • v‖) (fun i => (((waves c).seen_flows _ continuous_const).sub ((Complex.continuous_ofReal.comp (cs i)).smul continuous_const)).norm)
    (fun i t _ => by
      show _ = ‖time (c * -t) (pointer hb N Λ Q (σ i) c (time (c * t) v)) - (swift (H k) (γ k) (σ i) t : ℂ) • v‖
      rw [← (time (c * t)).norm_map (time (c * -t) _ - _), map_sub, map_smul, ← time_add, show c * t + c * -t = 0 by ring, time_zero]) fun i => near₂ (k, i)
  refine ⟨Φ, Φ1, st, moment, fun d => (moment_in d).1, ?_, im, fun i => ?_⟩
  · have Φ0 : Φ ≠ 0 := fun h => by rw [h, norm_zero] at Φ1; exact zero_ne_one Φ1
    rw [chance_rest K0 _ Φ0, Φ1, one_pow, div_one]
    linarith
  · have o' := ga i
    rwa [gap_sq] at o'

/-- **For any clocks at rest**, at least one, there is such a state. -/
theorem constraint : Rests hb ρ σ (fun k T j => proper (H k) (γ k) (ρ j) T) fun k i => swift (H k) (γ k) (σ i) := by
  intro κ η δ τ κ0 η0 δ0 τ0
  have v : ∀ _ : S, volume (∅ : Set ℝ) ≤ ENNReal.ofReal (1 / 2) := fun _ => by rw [measure_empty]; exact zero_le _
  have h : Found hb (fun _ _ => False) κ η δ τ ρ σ (fun k T j => proper (H k) (γ k) (ρ j) T) fun k i => swift (H k) (γ k) (σ i) :=
    found hb g ρ0 j₀ σ0 κ0 η0 δ0 τ0 (fun _ => MeasurableSet.empty) v fun _ _ no => False.elim no
  have p := plain hb h
  clear h
  exact p
end result

section spacetimes
/-- The spacetimes of the two kinds: those with both polarizations, with the two parameters `α` and `ν`, and those with a list of pulses. -/
noncomputable def shape : (ℝ × ℝ) ⊕ List (ℂ × ℝ) → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := Sum.elim (fun p => Entire.spacetime p.1 p.2) fun Q => Curvature.metric (tall Q) (quick Q)

/-- The conditions on the parameters: they are positive, and every pulse has a width. -/
def Fair : (ℝ × ℝ) ⊕ List (ℂ × ℝ) → Prop := Sum.elim (fun p => 0 < p.1 ∧ 0 < p.2) fun Q => ∃ ξ, 0 < ξ ∧ ∀ p ∈ Q, ξ ≤ p.1.re ∧ 0 ≤ p.2

/-- What the observables find in the states of the two kinds. -/
theorem fair_known : ∀ G, Fair G → Known (Sum.elim (fun p => Regained.states p.1 p.2) train G) (Sum.elim (fun p => Rated.axial p.1 p.2) (fun Q => Firm.shaped (Fleet.tones Q)) G) (Sum.elim (fun p => Priced.worth p.1 p.2) Fleet.energy G)
    (Sum.elim (fun p => Entire.height p.1 p.2) tall G) (Sum.elim (fun p τ ρ => Tempo.tempo p.1 p.2 ρ τ) quick G)
  | Sum.inl _, f => turned_known f.1 f.2
  | Sum.inr _, ⟨_, ξ0, hQ⟩ => train_known ξ0 hQ

theorem fair_empty : ∀ G, Fair G → ∀ (i j : Fin 4) (x : Fin 4 → ℝ), 0 < x 1 → Curvature.ricci (shape G) i j x = 0
  | Sum.inl _, f => fun i j x hx => Entire.vacuum f.1 f.2 i j x hx
  | Sum.inr _, ⟨_, ξ0, hQ⟩ => fun i j x hx => Curvature.pulse_empty (positive ξ0 hQ) i j x hx

theorem shape_rate : ∀ G ρ t, √(-shape G ![t, ρ, 0, 0] 0 0) = swift (Sum.elim (fun p => Entire.height p.1 p.2) tall G) (Sum.elim (fun p τ ρ => Tempo.tempo p.1 p.2 ρ τ) quick G) ρ t
  | Sum.inl _, ρ, t => turned_rate ρ t
  | Sum.inr _, ρ, t => train_rate _ _ ρ t

/-- **One total energy, and in it the time of every one of these spacetimes.** Take any finite number of spacetimes of the two kinds, any finite number of clocks at rest, at least one, and any finite number of further places. All these spacetimes solve Einstein's equations. The waves and the clocks have one total energy, the same for all spacetimes. For each spacetime there is a state of the whole on which this total energy acts like a number. In this state the clocks show the proper times of the metric for one and the same moment, no moment is special, and the rate of time at the further places is that of the metric at this moment. -/
theorem rests_all {S : Type*} [Fintype S] (G : S → (ℝ × ℝ) ⊕ List (ℂ × ℝ)) (fair : ∀ k, Fair (G k)) {b : ℝ} (hb : 1 / 2 < b) {m : ℕ} {ρ : Fin m → ℝ} (ρ0 : ∀ j, 0 < ρ j) (j₀ : Fin m) {I : Type*} [Fintype I] {σ : I → ℝ} (σ0 : ∀ i, 0 < σ i) :
    (∀ k (i j : Fin 4) (x : Fin 4 → ℝ), 0 < x 1 → Curvature.ricci (shape (G k)) i j x = 0) ∧
      Rests hb ρ σ (fun k T j => ∫ t in (0 : ℝ)..T, √(-shape (G k) ![t, ρ j, 0, 0] 0 0)) fun k i t => √(-shape (G k) ![t, σ i, 0, 0] 0 0) := by
  refine ⟨fun k => fair_empty _ (fair k), ?_⟩
  simp only [shape_rate]
  exact constraint hb (fun k => fair_known _ (fair k)) ρ0 j₀ σ0
end spacetimes

#print axioms load_self
#print axioms whole_energy
#print axioms whole_near
#print axioms gap_sq
#print axioms gap_le
#print axioms gap_hands
#print axioms tells_moment
#print axioms plain
#print axioms hands_show
#print axioms gap_along
#print axioms budget
#print axioms mostly
#print axioms kept
#print axioms found
#print axioms constraint
#print axioms fair_known
#print axioms fair_empty
#print axioms shape_rate
#print axioms rests_all
end Total
