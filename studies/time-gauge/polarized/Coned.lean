import Borne

/- **The spacetime that the waves and the rest masses bend together.** A rest mass on the axis takes a part of the full angle around it. The space near the axis is then a cone, and clocks there run faster by the same factor. This file writes the metric down for all spacetimes of the family. It is a solution of Einstein's equations for empty space away from the axis. The angle that is left near the axis is `q`, and the angle that is left far away is `q e ^ (-E)`. The rates in the result about the whole without a time are the rates of this metric. -/
namespace Coned
open Swaps hiding turn
open Mirror Weave Entries Glide Evolve Faithful Regained Adjoined Paced Applied Clocks Proper Superposed Dials Joined Stilled Capped Impartial Total Smallest Weighing Loaded Borne Definite
open Untimed (ladder reading)
open Filter Topology

/-- The two functions `H` and `γ` of a spacetime of the family. -/
noncomputable def high (G : (ℝ × ℝ) ⊕ List (ℂ × ℝ)) : ℝ → ℝ → ℝ := Sum.elim (fun p => Entire.height p.1 p.2) tall G
noncomputable def fast (G : (ℝ × ℝ) ⊕ List (ℂ × ℝ)) : ℝ → ℝ → ℝ := Sum.elim (fun p τ ρ => Tempo.tempo p.1 p.2 ρ τ) quick G
/-- The energy of its waves. -/
noncomputable def power (G : (ℝ × ℝ) ⊕ List (ℂ × ℝ)) : ℝ := Sum.elim (fun p => Priced.worth p.1 p.2) Fleet.energy G

/-- **The metric with a rest mass on the axis.** The rest mass leaves the part `q` of the full angle. The function `γ` becomes `γ - 2 log q`. -/
noncomputable def bent (q : ℝ) : (ℝ × ℝ) ⊕ List (ℂ × ℝ) → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
  Sum.elim (fun p => (Crosswise.parts (Entire.height p.1 p.2) (Entire.slope p.1 p.2) (Entire.twist p.1 p.2) fun t r => Tempo.tempo p.1 p.2 r t - 2 * Real.log q).metric) fun Q => Curvature.metric (tall Q) fun t r => quick Q t r - 2 * Real.log q

/-- Without a rest mass it is the metric of the waves alone. -/
theorem bent_one : ∀ G, bent 1 G = shape G
  | Sum.inl p => by simp only [bent, shape, Sum.elim_inl, Entire.spacetime, Real.log_one, mul_zero, sub_zero]
  | Sum.inr Q => by simp only [bent, shape, Sum.elim_inr, Real.log_one, mul_zero, sub_zero]

theorem lowered {γ a b : ℝ → ℝ → ℝ} (h : Curvature.Two γ a b) (x : ℝ) : Curvature.Two (fun t r => γ t r - x) a b := fun t r hr => ⟨(h t r hr).1.sub_const x, (h t r hr).2.sub_const x⟩

/-- **The metric solves Einstein's equations** for empty space, at every event away from the axis. -/
theorem bent_empty (q : ℝ) : ∀ G, Fair G → ∀ (i j : Fin 4) (x : Fin 4 → ℝ), 0 < x 1 → Curvature.ricci (bent q G) i j x = 0
  | Sum.inl _, f => fun i j x hx => by
    have w := Entire.first f.1 f.2
    exact Crosswise.First.empty ⟨w.height, w.slope, w.shift, w.other, lowered w.rate _⟩ i j x hx
  | Sum.inr _, ⟨_, ξ0, hQ⟩ => fun i j x hx => by
    have w := Curvature.pulse_wave (positive ξ0 hQ)
    exact Curvature.empty ⟨w.first, w.time, w.space, w.wave, lowered w.rate _⟩ i j x hx

theorem bent_time (q : ℝ) : ∀ G t ρ, bent q G ![t, ρ, 0, 0] 0 0 = -Real.exp (high G t ρ + (fast G t ρ - 2 * Real.log q))
  | Sum.inl p, t, ρ => by
    rw [Real.exp_add]
    show -(Real.exp (Entire.height p.1 p.2 t ρ) * Real.exp (Tempo.tempo p.1 p.2 ρ t - 2 * Real.log q)) = _
    rfl
  | Sum.inr Q, t, ρ => by simp [bent, Curvature.metric, high, fast]

theorem bent_out (q : ℝ) : ∀ G t ρ, bent q G ![t, ρ, 0, 0] 1 1 = Real.exp (high G t ρ + (fast G t ρ - 2 * Real.log q))
  | Sum.inl p, t, ρ => by
    rw [Real.exp_add]
    show Real.exp (Entire.height p.1 p.2 t ρ) * Real.exp (Tempo.tempo p.1 p.2 ρ t - 2 * Real.log q) = _
    rfl
  | Sum.inr Q, t, ρ => by simp [bent, Curvature.metric, high, fast]

theorem bent_along (q : ℝ) : ∀ G t ρ, bent q G ![t, ρ, 0, 0] 3 3 = Real.exp (-high G t ρ)
  | Sum.inl p, t, ρ => rfl
  | Sum.inr Q, t, ρ => by simp [bent, Curvature.metric, high]

variable {q : ℝ} (q0 : 0 < q)

/-- The rate of proper time of a clock at rest. -/
noncomputable def pace (q : ℝ) (G : (ℝ × ℝ) ⊕ List (ℂ × ℝ)) (t ρ : ℝ) : ℝ := √(-bent q G ![t, ρ, 0, 0] 0 0)
/-- The area that a unit step along the axis sweeps in a unit of the time `t`. -/
noncomputable def swept (q : ℝ) (G : (ℝ × ℝ) ⊕ List (ℂ × ℝ)) (t ρ : ℝ) : ℝ := √(-bent q G ![t, ρ, 0, 0] 0 0 * bent q G ![t, ρ, 0, 0] 3 3)
/-- **The part of the full angle that is left at a distance.** All areas between the axis direction and a circle around the axis are `2 π ρ`. This is how fast `ρ` grows with the area between the axis direction and the way outwards. -/
noncomputable def opening (q : ℝ) (G : (ℝ × ℝ) ⊕ List (ℂ × ℝ)) (t ρ : ℝ) : ℝ := (√(bent q G ![t, ρ, 0, 0] 1 1 * bent q G ![t, ρ, 0, 0] 3 3))⁻¹

include q0
theorem half_log (x : ℝ) : Real.exp ((x - 2 * Real.log q) / 2) = q⁻¹ * Real.exp (x / 2) := by
  rw [show (x - 2 * Real.log q) / 2 = -Real.log q + x / 2 by ring, Real.exp_add, Real.exp_neg, Real.exp_log q0]

/-- **Every clock runs faster by the factor `1 / q`.** -/
theorem pace_is (G : (ℝ × ℝ) ⊕ List (ℂ × ℝ)) (t ρ : ℝ) : pace q G t ρ = q⁻¹ * swift (high G) (fast G) ρ t := by
  rw [pace, bent_time, neg_neg, ← Real.exp_half, ← add_sub_assoc, half_log q0]
  rfl

theorem swept_is (G : (ℝ × ℝ) ⊕ List (ℂ × ℝ)) (t ρ : ℝ) : swept q G t ρ = q⁻¹ * Real.exp (fast G t ρ / 2) := by
  rw [swept, bent_time, bent_along, neg_neg, ← Real.exp_add, ← Real.exp_half, ← half_log q0]
  congr 1
  ring

theorem open_is (G : (ℝ × ℝ) ⊕ List (ℂ × ℝ)) (t ρ : ℝ) : opening q G t ρ = q * Real.exp (-(fast G t ρ / 2)) := by
  rw [opening, bent_out, bent_along, ← Real.exp_add, ← Real.exp_half, Real.exp_neg, show high G t ρ + (fast G t ρ - 2 * Real.log q) + -high G t ρ = fast G t ρ - 2 * Real.log q by ring, half_log q0, mul_inv, inv_inv]
omit q0

/-- On the axis `γ` is zero. -/
theorem fast_axis : ∀ G, Fair G → ∀ t, Tendsto (fast G t) (𝓝[>] 0) (𝓝 0)
  | Sum.inl _, f => fun t => Brinks.tempo_axis f.1 f.2 t
  | Sum.inr Q, ⟨_, ξ0, hQ⟩ => fun t => by
    have c : ContinuousWithinAt (fun ρ => Clockrate.gamma Q ρ t) (Set.Ioi 0) 0 := (Clockrate.gamma_space (positive ξ0 hQ) 0 t).continuousAt.continuousWithinAt
    have := c.tendsto
    rwa [Clockrate.gamma_axis] at this

/-- Far away it is twice the energy of the waves. -/
theorem fast_far : ∀ G, Fair G → ∀ t, Tendsto (fast G t) atTop (𝓝 (2 * power G))
  | Sum.inl _, f => fun t => Brinks.tempo_far f.1 f.2 t
  | Sum.inr _, ⟨_, ξ0, hQ⟩ => fun t => Clockrate.gamma_far (positive ξ0 hQ) t

include q0
/-- **Near the axis the part `q` of the angle is left**, and a unit step along the axis sweeps the area `1 / q` in a unit of time. -/
theorem near_axis (G : (ℝ × ℝ) ⊕ List (ℂ × ℝ)) (f : Fair G) (t : ℝ) : Tendsto (opening q G t) (𝓝[>] 0) (𝓝 q) ∧ Tendsto (swept q G t) (𝓝[>] 0) (𝓝 q⁻¹) := by
  have h := (fast_axis G f t).div_const 2
  rw [zero_div] at h
  constructor
  · have := ((Real.continuous_exp.tendsto _).comp h.neg).const_mul q
    rw [neg_zero, Real.exp_zero, mul_one] at this
    exact this.congr fun ρ => (open_is q0 G t ρ).symm
  · have := ((Real.continuous_exp.tendsto _).comp h).const_mul q⁻¹
    rw [Real.exp_zero, mul_one] at this
    exact this.congr fun ρ => (swept_is q0 G t ρ).symm

/-- **Far away the part `q e ^ (-E)` of the angle is left.** The rest mass and the waves multiply. -/
theorem far_away (G : (ℝ × ℝ) ⊕ List (ℂ × ℝ)) (f : Fair G) (t : ℝ) : Tendsto (opening q G t) atTop (𝓝 (q * Real.exp (-power G))) ∧ Tendsto (swept q G t) atTop (𝓝 (q⁻¹ * Real.exp (power G))) := by
  have h := (fast_far G f t).div_const 2
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h
  exact ⟨(((Real.continuous_exp.tendsto _).comp h.neg).const_mul q).congr fun ρ => (open_is q0 G t ρ).symm, (((Real.continuous_exp.tendsto _).comp h).const_mul q⁻¹).congr fun ρ => (swept_is q0 G t ρ).symm⟩
omit q0

/-- The rate of a clock at each place, from the metric. On the axis and far away it is the limit of the swept area. -/
def Rate (q : ℝ) (G : (ℝ × ℝ) ⊕ List (ℂ × ℝ)) (r : ℝ → ℝ) : Station → Prop
  | Station.axis => ∀ t, Tendsto (swept q G t) (𝓝[>] 0) (𝓝 (r t))
  | Station.out ρ => ∀ t, r t = pace q G t ρ
  | Station.away => ∀ t, Tendsto (swept q G t) atTop (𝓝 (r t))

theorem rate_is (q0 : 0 < q) (G : (ℝ × ℝ) ⊕ List (ℂ × ℝ)) (f : Fair G) : ∀ p : Station, Rate q G (Station.pace (high G) (fast G) q (power G) p) p
  | Station.axis => fun t => (near_axis q0 G f t).2
  | Station.out ρ => fun t => (pace_is q0 G t ρ).symm
  | Station.away => fun t => (far_away q0 G f t).2

/-- **Clocks that bend space, in a whole without a time.** Take any finite number of spacetimes of the two kinds. In each of them a rest mass on the axis leaves the part `q k` of the full angle. The metric that the waves and this mass bend together solves Einstein's equations. The part `left` of the angle that is left in the end is given. This gives the total energy. There are clocks on the axis, at distances from it, and far away, at least one, and further places. For all errors, however small, there are clocks such that for each of the spacetimes the following holds. There is a rest mass far away, nearly the one that Einstein's equation asks for, and a state `Φ` of the whole that the law leaves as it is. In this state the clocks show the times of the bent spacetime for one common moment. No moment is special. At further places the rate of time is the one of the bent metric at this moment. -/
theorem bends {S : Type*} [Fintype S] (G : S → (ℝ × ℝ) ⊕ List (ℂ × ℝ)) (fair : ∀ k, Fair (G k)) {q : S → ℝ} (q0 : ∀ k, 0 < q k) {left : ℝ} (room : ∀ k, left < q k * Real.exp (-power (G k)))
    {b : ℝ} (hb : 1 / 2 < b) {m : ℕ} {p : Fin m → Station} (good : ∀ j, Station.Good (p j)) (j₀ : Fin m) {I : Type*} [Fintype I] {σ : I → ℝ} (σ0 : ∀ i, 0 < σ i) :
    (∀ k (i j : Fin 4) (x : Fin 4 → ℝ), 0 < x 1 → Curvature.ricci (bent (q k) (G k)) i j x = 0) ∧
    (∀ k t, Tendsto (opening (q k) (G k) t) (𝓝[>] 0) (𝓝 (q k)) ∧ Tendsto (opening (q k) (G k) t) atTop (𝓝 (q k * Real.exp (-power (G k))))) ∧
    ∃ r : S → Fin m → ℝ → ℝ, (∀ k j, Rate (q k) (G k) (r k j) (p j)) ∧
      ∀ κ η δ τ : ℝ, 0 < κ → 0 < η → 0 < δ → 0 ≤ τ → ∃ P, 0 < P ∧ ∃ Q : ℝ, ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ᶠ Λ : ℕ in atTop, ∀ᶠ c in atTop, ∀ k, ∃ ν, 0 < ν ∧ |ν - (q k * Real.exp (-power (G k)) - left)| ≤ η ∧ ∃ Φ : World (Fin m → Fin K), ‖Φ‖ = 1 ∧
        (∀ s, ‖(law hb (q k) left ν (ladder K P) p N Λ Q c).go s Φ - Φ‖ ≤ κ * |s|) ∧ ∃ moment : (Fin m → Fin K) → ℝ, (∀ d, 0 ≤ moment d) ∧
        1 - η ≤ chance {d | ∀ j, |reading K P (d j) - ∫ t in (0 : ℝ)..moment d, r k j t| ≤ δ} Φ ∧
        (∀ t, chance {d | |moment d - t| ≤ τ} Φ ≤ η) ∧ ∀ i, ∑ d, ‖(((q k)⁻¹ : ℝ) : ℂ) • pointer hb N Λ Q (σ i) c (dial Φ d) - (pace (q k) (G k) (moment d) (σ i) : ℂ) • dial Φ d‖ ^ 2 ≤ η := by
  refine ⟨fun k => bent_empty _ _ (fair k), fun k t => ⟨(near_axis (q0 k) _ (fair k) t).1, (far_away (q0 k) _ (fair k) t).1⟩, fun k j => Station.pace (high (G k)) (fast (G k)) (q k) (power (G k)) (p j), fun k j => rate_is (q0 k) _ (fair k) _, fun κ η δ τ κ0 η0 δ0 τ0 => ?_⟩
  let w := 1 + ∑ k, ((q k)⁻¹) ^ 2
  have w1 : 1 ≤ w := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have wk : ∀ k, ((q k)⁻¹) ^ 2 ≤ w := fun k => (Finset.single_le_sum (f := fun k => ((q k)⁻¹) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ k)).trans (le_add_of_nonneg_left zero_le_one)
  have w0 : 0 < w := by linarith
  have small : η / w ≤ η := div_le_self η0.le w1
  obtain ⟨P, P0, Q, h⟩ := borne hb (fun k => fair_known _ (fair k)) q0 room good j₀ σ0 κ0 (div_pos η0 w0) δ0 τ0
  refine ⟨P, P0, Q, ?_⟩
  filter_upwards [h] with K h
  filter_upwards [h] with N h
  filter_upwards [h] with Λ h
  filter_upwards [h] with c h k
  obtain ⟨ν, ν0, νη, Φ, Φ1, still, moment, m0, ch, im, ga⟩ := h k
  refine ⟨ν, ν0, νη.trans small, Φ, Φ1, still, moment, m0, le_trans (by linarith) ch, fun t => (im t).trans small, fun i => ?_⟩
  have e : ∀ d, ‖(((q k)⁻¹ : ℝ) : ℂ) • pointer hb N Λ Q (σ i) c (dial Φ d) - (pace (q k) (G k) (moment d) (σ i) : ℂ) • dial Φ d‖ ^ 2 = ((q k)⁻¹) ^ 2 * ‖pointer hb N Λ Q (σ i) c (dial Φ d) - (swift (high (G k)) (fast (G k)) (σ i) (moment d) : ℂ) • dial Φ d‖ ^ 2 := fun d => by
    rw [pace_is (q0 k), Complex.ofReal_mul, ← smul_smul, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [e]
  rw [← Finset.mul_sum]
  refine (mul_le_mul (wk k) (ga i) (Finset.sum_nonneg fun d _ => sq_nonneg _) w0.le).trans_eq ?_
  field_simp

#print axioms bent_one
#print axioms lowered
#print axioms bent_empty
#print axioms bent_time
#print axioms bent_out
#print axioms bent_along
#print axioms half_log
#print axioms pace_is
#print axioms swept_is
#print axioms open_is
#print axioms fast_axis
#print axioms fast_far
#print axioms near_axis
#print axioms far_away
#print axioms rate_is
#print axioms bends
end Coned
