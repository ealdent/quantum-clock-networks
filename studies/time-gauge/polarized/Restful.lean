import Borne
import Followed

/- **A whole without a time, for any quantum system.** Take any quantum system with a motion. Let there be observables that have nearly sharp values along the motion for a long time. Some of them are the rates of clocks. Now add clocks with dials, each driven at its rate, so that the energy of the whole is the energy of the system plus the energy of each clock times its rate. Then there is a state of the whole in which nothing changes. In this state the clocks show their proper times for one common moment, no moment is special, and all other observables have the values that belong to this moment. How long and how sharp the values have to be depends on the rates and on the clocks only, not on the quantum system. -/
namespace Restful
open Dials Joined Stilled Impartial Total
open Untimed (ladder ready reading)
open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

section gap
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {m K : ℕ}

/-- The system together with the clocks. -/
abbrev Whole (V : Type*) [NormedAddCommGroup V] (m K : ℕ) := PiLp 2 fun _ : Fin m → Fin K => V

/-- For each joint reading `d` of the clocks: how far the observable `R` is from the number `a d`. -/
noncomputable def miss (R : V →L[ℂ] V) (a : (Fin m → Fin K) → ℝ) : Whole V m K →ₗ[ℂ] Whole V m K where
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

theorem miss_sq (R : V →L[ℂ] V) (a : (Fin m → Fin K) → ℝ) (Ψ : Whole V m K) : ‖miss R a Ψ‖ ^ 2 = ∑ d, ‖R (dial Ψ d) - (a d : ℂ) • dial Ψ d‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _

theorem miss_le (K0 : 0 < K) {Q : ℝ} {R : V →L[ℂ] V} (hR : ‖R‖ ≤ Q) {a : (Fin m → Fin K) → ℝ} (ha : ∀ d, |a d| ≤ Q) (Ψ : Whole V m K) : ‖miss R a Ψ‖ ≤ 2 * Q * ‖Ψ‖ := by
  have Q0 : 0 ≤ Q := (norm_nonneg _).trans hR
  rw [← dial_norm K0 Ψ, ← sq_le_sq₀ (norm_nonneg _) (by positivity), miss_sq, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  linarith [R.le_of_opNorm_le hR (dial Ψ d), mul_le_mul_of_nonneg_right (ha d) (norm_nonneg (dial Ψ d))]

/-- If the hands show a point, and the observable is nearly sharp there, the miss is small. -/
theorem miss_hands (K0 : 0 < K) (R : V →L[ℂ] V) {a : (Fin m → Fin K) → ℝ} {x e Q : ℝ} {D : Set (Fin m → Fin K)} (h1 : ∀ d ∈ D, |a d - x| ≤ e) (h2 : ∀ d, |a d - x| ≤ Q) (t : Fin m → ℝ) {w : V} (w1 : ‖w‖ = 1) : ‖miss R a (hands K t w)‖ ^ 2 ≤ 2 * ‖R w - (x : ℂ) • w‖ ^ 2 + 2 * (e ^ 2 + Q ^ 2 * ‖out D (hands K t w)‖ ^ 2) := by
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
  rw [miss_sq]
  refine (Finset.sum_le_sum fun d _ => one d).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, n, ← Finset.mul_sum, out_sq, Finset.sum_filter]
  ring

theorem hands_far {P δ : ℝ} (K0 : 0 < K) (δ0 : 0 < δ) (δP : 4 * δ ≤ P) {s : Fin m → ℝ} (s0 : ∀ j, 0 ≤ s j) (sP : ∀ j, 2 * s j ≤ P) (v : V) {D : Set (Fin m → Fin K)} (hD : Untimed.near K P s δ ⊆ D) : ‖out D (hands K (fun j => 1 / 4 + s j / P) v)‖ ^ 2 ≤ m / (4 * (δ / P) ^ 2 * K) * ‖v‖ ^ 2 := by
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

/-- How well the observable agrees with its value at the moment that the clocks show, near a state with sharp clocks. -/
theorem miss_along (K0 : 0 < K) {R : V →L[ℂ] V} {a : (Fin m → Fin K) → ℝ} {Q e e₁ h x : ℝ} {D : Set (Fin m → Fin K)} {Ψ : Whole V m K} {t : Fin m → ℝ} {w : V} (hR : ‖R‖ ≤ Q) (aQ : ∀ d, 0 ≤ a d ∧ a d ≤ Q) (st : 0 ≤ x ∧ x ≤ Q)
    (hD : ∀ d ∈ D, |a d - x| ≤ e₁) (w1 : ‖w‖ = 1) (hh : ‖R w - (x : ℂ) • w‖ = h) (oy : ‖out D (hands K t w)‖ ≤ e) (n : ‖Ψ - hands K t w‖ ≤ e) : ‖miss R a Ψ‖ ^ 2 ≤ 8 * Q * h + (4 * e₁ ^ 2 + 12 * Q ^ 2 * e ^ 2) := by
  have Q0 : 0 ≤ Q := st.1.trans st.2
  have h2 : h ≤ 2 * Q := by
    rw [← hh]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg st.1, w1, mul_one]
    have := R.le_of_opNorm_le hR w
    rw [w1, mul_one] at this
    linarith [st.2]
  have h3 : 0 ≤ h := hh ▸ norm_nonneg _
  have gy := miss_hands K0 R (a := a) (x := x) (e := e₁) (Q := Q) (D := D) hD (fun d => abs_le.mpr ⟨by linarith [(aQ d).1, st.2], by linarith [(aQ d).2, st.1]⟩) t w1
  rw [hh] at gy
  have oy' := pow_le_pow_left₀ (norm_nonneg _) oy 2
  have gy' : ‖miss R a (hands K t w)‖ ^ 2 ≤ 4 * Q * h + 2 * (e₁ ^ 2 + Q ^ 2 * e ^ 2) := by
    refine gy.trans (add_le_add (by nlinarith) ?_)
    have := mul_le_mul_of_nonneg_left oy' (sq_nonneg Q)
    linarith
  have tri : ‖miss R a Ψ‖ ≤ ‖miss R a (hands K t w)‖ + 2 * Q * e := by
    have s : miss R a Ψ = miss R a (hands K t w) + miss R a (Ψ - hands K t w) := by rw [← map_add, add_sub_cancel]
    rw [s]
    have g := miss_le K0 hR (fun d => by rw [abs_of_nonneg (aQ d).1]; exact (aQ d).2) (Ψ - hands K t w)
    exact (norm_add_le _ _).trans (by linarith [g.trans (mul_le_mul_of_nonneg_left n (by linarith : 0 ≤ 2 * Q))])
  refine (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans ?_
  nlinarith [sq_nonneg (‖miss R a (hands K t w)‖ - 2 * Q * e)]

/-- A constant value can be asked for each level in the place of each reading. -/
theorem miss_level (K0 : 0 < K) (R : V →L[ℂ] V) (u : ℝ) (Ψ : Whole V m K) : ‖miss R (fun _ => u) Ψ‖ ^ 2 = ∑ l, ‖R (Ψ l) - (u : ℂ) • Ψ l‖ ^ 2 := by
  let Θ : Whole V m K := WithLp.toLp 2 fun l => R (Ψ l) - (u : ℂ) • Ψ l
  have e : miss R (fun _ => u) Ψ = dial Θ := by
    ext d
    show R (dial Ψ d) - (u : ℂ) • dial Ψ d = dial Θ d
    show R (∑ l, tooth d l • Ψ l) - (u : ℂ) • ∑ l, tooth d l • Ψ l = ∑ l, tooth d l • (R (Ψ l) - (u : ℂ) • Ψ l)
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_sub, smul_comm (u : ℂ)]
  rw [e, dial_norm K0, PiLp.norm_sq_eq_of_L2]
  rfl
end gap


section whole
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {m : ℕ}

/-- The energy of the clocks: the energy of each clock times its rate. -/
noncomputable def hung (R : Fin m → V →L[ℂ] V) (ε : Fin m → ℝ) : V →L[ℂ] V := ∑ j, (ε j : ℂ) • R j

theorem hung_self {R : Fin m → V →L[ℂ] V} (hR : ∀ j, IsSelfAdjoint (R j)) (ε : Fin m → ℝ) : IsSelfAdjoint (hung R ε) :=
  Finset.sum_induction _ IsSelfAdjoint (fun _ _ => IsSelfAdjoint.add) (IsSelfAdjoint.zero _) fun j _ => IsSelfAdjoint.smul (show IsSelfAdjoint ((ε j : ℝ) : ℂ) from Complex.conj_ofReal _) (hR j)

/-- **The motion of the whole**: the system, and clocks that run at the rates `R j`. -/
noncomputable def both (W : Motion V) {R : Fin m → V →L[ℂ] V} (hR : ∀ j, IsSelfAdjoint (R j)) (K : ℕ) (P : ℝ) : Motion (Whole V m K) := side fun l => W.join (hung R (ladder K P l)) (hung_self hR _)

/-- At the start the hands of all clocks are at one quarter of the dial. -/
noncomputable def start (K : ℕ) (v : V) : Whole V m K := WithLp.toLp 2 fun l => ready K l • v

omit [CompleteSpace V] in
theorem start_hands (K : ℕ) (P : ℝ) (v : V) : start (m := m) K v = hands K (fun _ => 1 / 4 + (0 : ℝ) / P) v := by
  ext l
  show ready K l • v = (∏ j, (((√K)⁻¹ : ℝ) : ℂ) * turn (-(l j * (1 / 4 + 0 / P)))) • v
  simp only [ready, zero_div, add_zero]

omit [CompleteSpace V] in
/-- After the proper times `s` the hands have moved by `s / P`. -/
theorem hands_moved (K : ℕ) (P : ℝ) (s : Fin m → ℝ) (v : V) (l : Fin m → Fin K) : hands K (fun j => 1 / 4 + s j / P) v l = ready K l • Complex.exp (-Complex.I * (∑ j, ladder K P l j * s j : ℝ)) • v := by
  show (∏ j, (((√K)⁻¹ : ℝ) : ℂ) * turn (-(l j * (1 / 4 + s j / P)))) • v = _
  rw [smul_smul]
  congr 1
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, ready, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have e : Complex.exp (-Complex.I * (ladder K P l j * s j : ℝ)) = turn (-(l j * (s j / P))) := by
    rw [turn, ladder]
    congr 1
    push_cast
    ring
  rw [e, mul_assoc, ← turn_add]
  exact congrArg (fun x => (((√K)⁻¹ : ℝ) : ℂ) * turn x) (by ring)

omit [CompleteSpace V] in
theorem time_moves {r : ℝ → ℝ} (cr : Continuous r) (t : ℝ) : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, r s) (r t) t :=
  intervalIntegral.integral_hasDerivAt_right (cr.intervalIntegrable _ _) (cr.stronglyMeasurableAtFilter _ _) cr.continuousAt

/-- **The hands follow the proper times.** If the rates are sharp up to `e` until the time `Z`, the hands show the proper times until then. -/
theorem hands_follow {K : ℕ} (K0 : 0 < K) {P : ℝ} (P0 : 0 < P) (W : Motion V) {v : V} (v1 : ‖v‖ = 1) {R : Fin m → V →L[ℂ] V} (hR : ∀ j, IsSelfAdjoint (R j)) {r : Fin m → ℝ → ℝ} (cr : ∀ j, Continuous (r j)) {Z e : ℝ} (e0 : 0 ≤ e)
    (sharp : ∀ t ∈ Set.Icc 0 Z, ∀ j, ‖W.seen (R j) t v - (r j t : ℂ) • v‖ ≤ e) {t : ℝ} (ht : t ∈ Set.Icc 0 Z) :
    ‖(both W hR K P).go t (start K v) - hands K (fun j => 1 / 4 + (∫ s in (0 : ℝ)..t, r j s) / P) (W.go t v)‖ ^ 2 ≤ 2 * (Z * ((∑ l : Fin m → Fin K, ∑ j, ladder K P l j) * e)) := by
  have ε0 : ∀ l j, 0 ≤ ladder (m := m) K P l j := fun l j => div_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (Nat.cast_nonneg _)) P0.le
  set F := ∑ l : Fin m → Fin K, ∑ j, ladder K P l j
  have Fl : ∀ l : Fin m → Fin K, ∑ j, ladder K P l j ≤ F := fun l => Finset.single_le_sum (f := fun l => ∑ j, ladder (m := m) K P l j) (fun l _ => Finset.sum_nonneg fun j _ => ε0 l j) (Finset.mem_univ l)
  have F0 : 0 ≤ F := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ => ε0 l j
  have Z0 : 0 ≤ Z := ht.1.trans ht.2
  let θ : (Fin m → Fin K) → ℝ → ℝ := fun l t => ∑ j, ladder K P l j * ∫ s in (0 : ℝ)..t, r j s
  have one : ∀ l, ‖(W.join (hung R (ladder K P l)) (hung_self hR _)).go t v - Complex.exp (-Complex.I * θ l t) • W.go t v‖ ^ 2 ≤ 2 * (Z * (F * e)) := fun l => by
    have cl : Continuous fun s => ∑ j, ladder K P l j * r j s := continuous_finset_sum _ fun j _ => continuous_const.mul (cr j)
    have h := W.join_phase (hung R (ladder K P l)) (hung_self hR _) (θ := θ l) cl (fun t => by simpa using HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (time_moves (cr j) t).const_mul (ladder K P l j)) (by simp [θ]) v ht.1
    refine h.trans ?_
    rw [v1, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have i := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => F * e) ht.1 (((W.seen_flows _ continuous_const).sub ((Complex.continuous_ofReal.comp cl).smul continuous_const)).norm.intervalIntegrable 0 t) intervalIntegrable_const fun s hs => by
      show ‖W.seen (hung R (ladder K P l)) s v - ((∑ j, ladder K P l j * r j s : ℝ) : ℂ) • v‖ ≤ F * e
      have q : W.seen (hung R (ladder K P l)) s v - ((∑ j, ladder K P l j * r j s : ℝ) : ℂ) • v = ∑ j, (ladder K P l j : ℂ) • (W.seen (R j) s v - (r j s : ℂ) • v) := by
        simp only [Motion.seen, hung, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.sum_smul, Complex.ofReal_mul, mul_smul]
      rw [q]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (Fl l) e0)))
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ε0 l j)]
      exact mul_le_mul_of_nonneg_left (sharp s ⟨hs.1, hs.2.trans ht.2⟩ j) (ε0 l j)
    refine i.trans ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht.2 (by positivity)
  have n : ∑ l : Fin m → Fin K, ‖ready K l‖ ^ 2 = 1 := by
    have h : ‖start (m := m) K v‖ ^ 2 = 1 := by rw [start_hands K 1, hands_norm K0, v1, one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    show _ = ‖ready K l • v‖ ^ 2
    rw [norm_smul, v1, mul_one]
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum fun l _ => ?_).trans_eq ((Finset.sum_mul _ _ _).symm.trans (by rw [n, one_mul]))
  show ‖(W.join (hung R (ladder K P l)) (hung_self hR _)).go t (ready K l • v) - hands K (fun j => 1 / 4 + (∫ s in (0 : ℝ)..t, r j s) / P) (W.go t v) l‖ ^ 2 ≤ ‖ready K l‖ ^ 2 * (2 * (Z * (F * e)))
  rw [hands_moved, map_smul, ← smul_sub, norm_smul, mul_pow]
  exact mul_le_mul_of_nonneg_left (one l) (sq_nonneg _)
end whole


section kept
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {m : ℕ}

/-- **The state is found in a history with sharp clocks.** Here `N t` has the readings that belong to the moment `t`, and `a d` is the moment that belongs to the reading `d`. The `B i` are any questions whose answers are small in the history. -/
theorem kept_in {K : ℕ} {I : Type*} [Fintype I] (K0 : 0 < K) (U : Motion (Whole V m K)) {x : Whole V m K} (x1 : ‖x‖ = 1) {θ : ℝ → Fin m → ℝ} {w : ℝ → V} (w1 : ∀ t, ‖w t‖ = 1) {κ η τ : ℝ} (κ0 : 0 < κ) (η0 : 0 < η) (τ0 : 0 ≤ τ) {n : ℕ} (hn : 8 / η < n) {T Z Q : ℝ}
    (hT : long (min κ (η / (16 * (4 * n * (τ + 1))))) (min η ((η / 8) ^ 2)) 1 (Fintype.card (Option (I ⊕ Fin n))) ≤ T) (T0 : 0 ≤ T) (hZ : T + 4 * n * (τ + 1) ≤ Z) (Q1 : 1 ≤ Q)
    (track : ∀ t ∈ Set.Icc 0 Z, ‖U.go t x - hands K (θ t) (w t)‖ ≤ 1 / (8 * Q * (Z + 1))) {N : ℝ → Set (Fin m → Fin K)} (aim : ∀ t ∈ Set.Icc 0 Z, ‖out (N t) (hands K (θ t) (w t))‖ ≤ 1 / (8 * Q * (Z + 1)))
    {a : (Fin m → Fin K) → ℝ} (ha : ∀ t ∈ Set.Icc 0 Z, ∀ d ∈ N t, |a d - t| ≤ 1 / (2 * (Z + 1))) {D : Set (Fin m → Fin K)} (hD : ∀ t ∈ Set.Icc 0 T, N t ⊆ D)
    (B : I → Whole V m K →L[ℂ] Whole V m K) (hB : ∀ i, ∫ t in (0 : ℝ)..T, ‖B i (U.go t x)‖ ^ 2 ≤ 1) :
    ∃ Φ : Whole V m K, ‖Φ‖ = 1 ∧ Still U κ Φ ∧ ‖out D Φ‖ ^ 2 ≤ η ∧ (∀ z, chance {d | |a d - z| ≤ τ} Φ ≤ η) ∧ ∀ i, ‖B i Φ‖ ^ 2 ≤ η := by
  have N0 : (0 : ℝ) < n := (by positivity : 0 < 8 / η).trans hn
  have n0 : 0 < n := by exact_mod_cast N0
  have ℓ0 : 0 < τ + 1 := by linarith
  have S0 : 0 < 4 * n * (τ + 1) := by positivity
  have TZ : T ≤ Z := by linarith
  have Z0 : 0 ≤ Z := T0.trans TZ
  have inZ : ∀ t ∈ Set.Icc 0 T, t ∈ Set.Icc 0 Z := fun t ht => ⟨ht.1, ht.2.trans TZ⟩
  have y1 : ∀ t, ‖hands K (θ t) (w t)‖ = 1 := fun t => (hands_norm K0 _ _).trans (w1 t)
  let ω := 1 / (2 * (Z + 1))
  have ω0 : 0 ≤ ω := by positivity
  let A : Whole V m K →L[ℂ] Whole V m K := (out D).mkContinuous 1 fun Ψ => by rw [one_mul]; exact out_le K0 D Ψ
  have hA : ∫ t in (0 : ℝ)..T, ‖A (U.go t x)‖ ^ 2 ≤ 1 := by
    refine flat U A x T0 ((budget T0 TZ Q1 (h := 0) (by positivity)).2.1.trans (by norm_num)) fun t ht => ?_
    show ‖out D (U.go t x)‖ ≤ _
    rw [← sub_add_cancel (U.go t x) (hands K (θ t) (w t)), map_add]
    have p := (out_le K0 D (U.go t x - hands K (θ t) (w t))).trans (track t (inZ t ht))
    have q := (out_mono (hD t ht) _).trans (aim t (inZ t ht))
    refine (norm_add_le _ _).trans ((add_le_add p q).trans_eq ?_)
    ring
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
end kept

section result
variable {m : ℕ} {I : Type*} [Fintype I]

/-- **The scales of the clocks.** Up to the time `Z` all values are at most `Q`, the clocks do not run further than half of their period `P`, and two moments with nearly the same reading of one clock are nearly the same. -/
theorem scales {r : Fin m → ℝ → ℝ} (cr : ∀ j, Continuous (r j)) (r0 : ∀ j t, 0 < r j t) (j₀ : Fin m) {f : I → ℝ → ℝ} (cf : ∀ i, Continuous (f i)) (C : ℝ) {Z δ : ℝ} (Z0 : 0 ≤ Z) (δ0 : 0 < δ) :
    ∃ P : ℝ, 0 < P ∧ ∃ Q : ℝ, 1 ≤ Q ∧ C ≤ Q ∧ ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ 4 * δ' ≤ P ∧ (∀ i, ∀ s ∈ Set.Icc 0 (Z + 1), f i s ≤ Q) ∧
    (∀ j t, 0 ≤ t → 0 ≤ ∫ s in (0 : ℝ)..t, r j s) ∧ (∀ j t, t ≤ Z → 2 * (∫ s in (0 : ℝ)..t, r j s) ≤ P) ∧
    ∀ t ∈ Set.Icc 0 (Z + 1), ∀ t' ∈ Set.Icc 0 (Z + 1), |(∫ s in (0 : ℝ)..t', r j₀ s) - ∫ s in (0 : ℝ)..t, r j₀ s| ≤ 2 * δ' → |t' - t| ≤ 1 / (2 * (Z + 1)) ∧ ∀ i, |f i t' - f i t| ≤ 1 / (4 * (Z + 1)) := by
  choose Q₁ hQ₁ using fun i => (isCompact_Icc (a := 0) (b := Z + 1)).exists_bound_of_continuousOn (cf i).continuousOn
  let Q := 1 + (|C| + ∑ i, |Q₁ i|)
  have p₁ : 0 ≤ ∑ i, |Q₁ i| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have Q1 : 1 ≤ Q := le_add_of_nonneg_right (add_nonneg (abs_nonneg _) p₁)
  have hQ : ∀ i, ∀ s ∈ Set.Icc 0 (Z + 1), f i s ≤ Q := fun i s hs => by
    have a := (le_abs_self _).trans (hQ₁ i s hs)
    have b := (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |Q₁ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
    show _ ≤ 1 + _
    linarith [a.trans b, abs_nonneg C]
  let s' : Fin m → ℝ → ℝ := fun j t => ∫ s in (0 : ℝ)..t, r j s
  have up : ∀ j, Monotone (s' j) := fun j => by
    refine monotone_of_deriv_nonneg (fun t => (time_moves (cr j) t).differentiableAt) fun t => ?_
    rw [(time_moves (cr j) t).deriv]
    exact (r0 j t).le
  have s0 : ∀ j t, 0 ≤ t → 0 ≤ s' j t := fun j t ht => (intervalIntegral.integral_same (f := r j)).symm.le.trans (up j ht)
  have close : ∀ᶠ δ' in 𝓝[>] (0 : ℝ), ∀ t ∈ Set.Icc 0 (Z + 1), ∀ t' ∈ Set.Icc 0 (Z + 1), |s' j₀ t' - s' j₀ t| ≤ 2 * δ' → |t' - t| ≤ 1 / (2 * (Z + 1)) ∧ ∀ i, |f i t' - f i t| ≤ 1 / (4 * (Z + 1)) := by
    have a := Borne.tells (cr j₀) (r0 j₀) (T := Z + 1) (by linarith) (by positivity : 0 < 1 / (2 * (Z + 1)))
    have b : ∀ i, ∀ᶠ δ' in 𝓝[>] (0 : ℝ), ∀ t ∈ Set.Icc 0 (Z + 1), ∀ t' ∈ Set.Icc 0 (Z + 1), |s' j₀ t' - s' j₀ t| ≤ 2 * δ' → |f i t' - f i t| ≤ 1 / (4 * (Z + 1)) := fun i => by
      have uc := (isCompact_Icc (a := 0) (b := Z + 1)).uniformContinuousOn_of_continuous (cf i).continuousOn
      obtain ⟨ω, ω0, hω⟩ := Metric.uniformContinuousOn_iff_le.mp uc (1 / (4 * (Z + 1))) (by positivity)
      filter_upwards [Borne.tells (cr j₀) (r0 j₀) (T := Z + 1) (by linarith) ω0] with δ' h t ht t' ht' n
      exact hω t' ht' t ht (h t ht t' ht' n)
    filter_upwards [a, eventually_all.mpr b] with δ' a b t ht t' ht' n using ⟨a t ht t' ht' n, fun i => b i t ht t' ht' n⟩
  obtain ⟨δ', close, δ'0, δ'δ⟩ := (close.and (Ioc_mem_nhdsGT δ0)).exists
  let P := 4 * δ' + ∑ j, 2 * s' j Z
  have sum0 : 0 ≤ ∑ j, 2 * s' j Z := Finset.sum_nonneg fun j _ => by linarith [s0 j Z Z0]
  have δP : 4 * δ' ≤ P := le_add_of_nonneg_right sum0
  have sP : ∀ j t, t ≤ Z → 2 * s' j t ≤ P := fun j t ht => by
    have a := Finset.single_le_sum (f := fun j => 2 * s' j Z) (fun j _ => by linarith [s0 j Z Z0]) (Finset.mem_univ j)
    have b := up j ht
    show _ ≤ 4 * δ' + _
    linarith
  have P0 : 0 < P := by linarith
  exact ⟨P, P0, Q, Q1, by show C ≤ 1 + _; linarith [le_abs_self C], δ', δ'0, δ'δ, δP, hQ, s0, sP, close⟩

universe u

/-- **A state without a time, for any system with sharp rates.** Let `r j` be positive rates, and let `f i` be other values that change in time. For any small errors there are a period `P` for the dials, a time `Z`, and for each large number `K` of marks an accuracy `e` such that the following holds for every quantum system. Suppose that the observables `R j` and `A i` have the values `r j` and `f i` up to `e` along a history of the system until the time `Z`. Add clocks that run at the rates `R j`. Then the whole has a state `Φ` in which nothing changes. In this state the clocks show their proper times for one common moment, no moment is special, and the `A i` have the values that belong to this moment. -/
theorem timeless {r : Fin m → ℝ → ℝ} (cr : ∀ j, Continuous (r j)) (r0 : ∀ j t, 0 < r j t) (j₀ : Fin m) {f : I → ℝ → ℝ} (cf : ∀ i, Continuous (f i)) (f0 : ∀ i t, 0 ≤ f i t) (C : ℝ) {κ η δ τ : ℝ} (κ0 : 0 < κ) (η0 : 0 < η) (δ0 : 0 < δ) (τ0 : 0 ≤ τ) :
    ∃ P, 0 < P ∧ ∃ Z, 0 ≤ Z ∧ ∀ᶠ K : ℕ in atTop, ∃ e, 0 < e ∧ ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (W : Motion V) (v : V), ‖v‖ = 1 →
      ∀ (R : Fin m → V →L[ℂ] V) (hR : ∀ j, IsSelfAdjoint (R j)) (A : I → V →L[ℂ] V), (∀ i, ‖A i‖ ≤ C) →
      (∀ t ∈ Set.Icc 0 Z, ∀ j, ‖R j (W.go t v) - (r j t : ℂ) • W.go t v‖ ≤ e) → (∀ t ∈ Set.Icc 0 Z, ∀ i, ‖A i (W.go t v) - (f i t : ℂ) • W.go t v‖ ≤ e) →
      ∃ Φ : Whole V m K, ‖Φ‖ = 1 ∧ Still (both W hR K P) κ Φ ∧ ∃ moment : (Fin m → Fin K) → ℝ, (∀ d, 0 ≤ moment d) ∧
        1 - η ≤ chance {d | d ∈ Untimed.near K P (fun j => ∫ s in (0 : ℝ)..moment d, r j s) δ} Φ ∧ (∀ t, chance {d | |moment d - t| ≤ τ} Φ ≤ η) ∧
        ∀ i, ∑ d, ‖A i (dial Φ d) - (f i (moment d) : ℂ) • dial Φ d‖ ^ 2 ≤ η := by
  classical
  let n := ⌊8 / η⌋₊ + 1
  have hn : 8 / η < n := by
    show 8 / η < ((⌊8 / η⌋₊ + 1 : ℕ) : ℝ)
    rw [Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  let T := max (long (min κ (η / (16 * (4 * n * (τ + 1))))) (min η ((η / 8) ^ 2)) 1 (Fintype.card (Option (I ⊕ Fin n)))) 0
  let Z := T + 4 * n * (τ + 1)
  have T0 : 0 ≤ T := le_max_right _ _
  have TZ : T ≤ Z := le_add_of_nonneg_right (by positivity)
  have Z0 : 0 ≤ Z := T0.trans TZ
  obtain ⟨P, P0, Q, Q1, CQ, δ', δ'0, δ'δ, δP, hQ, s0, sP, close⟩ := scales cr r0 j₀ cf C Z0 δ0
  let s' : Fin m → ℝ → ℝ := fun j t => ∫ s in (0 : ℝ)..t, r j s
  refine ⟨P, P0, Z, Z0, ?_⟩
  let e₀ := 1 / (8 * Q * (Z + 1))
  have e0 : 0 < e₀ := by positivity
  have small : Tendsto (fun K : ℕ => m / (4 * (δ' / P) ^ 2) * (K : ℝ)⁻¹) atTop (𝓝 0) := by simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (m / (4 * (δ' / P) ^ 2))
  filter_upwards [small.eventually_le_const (by positivity : 0 < e₀ ^ 2), eventually_gt_atTop 0] with K hK K0
  let F := ∑ l : Fin m → Fin K, ∑ j, ladder K P l j
  have F0 : 0 ≤ F := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (Nat.cast_nonneg _)) P0.le
  let e := min (e₀ ^ 2 / (2 * (Z * F) + 1)) (1 / (16 * Q * (T + 1)))
  refine ⟨e, lt_min (by positivity) (by positivity), fun V _ _ _ W v v1 R hR A hA sR sA => ?_⟩
  have ee : 0 ≤ e := le_min (by positivity) (by positivity)
  obtain ⟨moment, moment_in, moment_at⟩ := Borne.timed (K := K) (P := P) (a := s') (r := f) j₀ Z0 close
  have w1 : ∀ t, ‖W.go t v‖ = 1 := fun t => ((W.go t).norm_map v).trans v1
  have seen : ∀ (B : V →L[ℂ] V) (x t : ℝ), ‖W.seen B t v - (x : ℂ) • v‖ = ‖B (W.go t v) - (x : ℂ) • W.go t v‖ := fun B x t => by
    rw [← (W.go t).norm_map, map_sub, map_smul, Motion.seen, W.back]
  let U := both W hR K P
  let hand' : ℝ → Whole V m K := fun t => hands K (fun j => 1 / 4 + s' j t / P) (W.go t v)
  have track : ∀ t ∈ Set.Icc 0 Z, ‖U.go t (start K v) - hand' t‖ ≤ 1 / (8 * Q * (Z + 1)) := fun t ht => by
    have h := hands_follow K0 P0 W v1 hR cr ee (fun t ht j => (seen (R j) (r j t) t).trans_le (sR t ht j)) ht
    refine (sq_le_sq₀ (norm_nonneg _) e0.le).mp (h.trans ?_)
    have a : (2 * (Z * F) + 1) * e ≤ e₀ ^ 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_left (e₀ ^ 2 / (2 * (Z * F) + 1)) (1 / (16 * Q * (T + 1)))) (by positivity : 0 ≤ 2 * (Z * F) + 1)
      rwa [mul_div_cancel₀ _ (by positivity : 2 * (Z * F) + 1 ≠ 0)] at this
    show 2 * (Z * (F * e)) ≤ e₀ ^ 2
    linarith
  have aim : ∀ t ∈ Set.Icc 0 Z, ‖out (Untimed.near K P (fun j => s' j t) δ') (hand' t)‖ ≤ 1 / (8 * Q * (Z + 1)) := fun t ht => by
    have h := hands_far K0 δ'0 δP (fun j => s0 j t ht.1) (fun j => sP j t ht.2) (W.go t v) subset_rfl
    rw [w1 t, one_pow, mul_one] at h
    exact (sq_le_sq₀ (norm_nonneg _) e0.le).mp (h.trans (le_trans (le_of_eq (by rw [← div_div, div_eq_mul_inv _ (K : ℝ)])) hK))
  have x1 : ‖start (m := m) K v‖ = 1 := by rw [start_hands K 1, hands_norm K0, v1]
  have hf : ∀ i d, 0 ≤ f i (moment d) ∧ f i (moment d) ≤ Q := fun i d => ⟨f0 i _, hQ i _ (moment_in d)⟩
  have missQ : ∀ i (Ψ : Whole V m K), ‖miss (A i) (fun d => f i (moment d)) Ψ‖ ≤ 2 * Q * ‖Ψ‖ := fun i => miss_le K0 ((hA i).trans CQ) fun d => by rw [abs_of_nonneg (hf i d).1]; exact (hf i d).2
  let B : I → Whole V m K →L[ℂ] Whole V m K := fun i => (miss (A i) fun d => f i (moment d)).mkContinuous (2 * Q) (missQ i)
  have hB : ∀ i, ∫ t in (0 : ℝ)..T, ‖B i (U.go t (start K v))‖ ^ 2 ≤ 1 := fun i => by
    let c := 8 * Q * e + (4 * (1 / (4 * (Z + 1))) ^ 2 + 12 * Q ^ 2 * (1 / (8 * Q * (Z + 1))) ^ 2)
    have i1 := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => c) T0 (((B i).continuous.comp (U.flows (start K v))).norm.pow 2 |>.intervalIntegrable 0 T) intervalIntegrable_const fun t ht => by
      show ‖miss (A i) (fun d => f i (moment d)) (U.go t (start K v))‖ ^ 2 ≤ c
      have t1 : t ∈ Set.Icc 0 Z := ⟨ht.1, ht.2.trans TZ⟩
      have h := miss_along K0 ((hA i).trans CQ) (hf i) (st := ⟨f0 i t, hQ i t ⟨ht.1, by linarith [t1.2]⟩⟩) (e₁ := 1 / (4 * (Z + 1))) (fun d hd => (moment_at t t1 d hd).2.2 i) (w1 t) rfl (aim t t1) (track t t1)
      refine h.trans (add_le_add_right (mul_le_mul_of_nonneg_left (sA t t1 i) (by positivity)) _)
    refine i1.trans ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have t2 : T * e ≤ 1 / (16 * Q) := by
      have := mul_le_mul_of_nonneg_left (min_le_right (e₀ ^ 2 / (2 * (Z * F) + 1)) (1 / (16 * Q * (T + 1)))) T0
      refine this.trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine le_trans (le_of_eq ?_) (budget T0 TZ Q1 t2).1
    simp only [c]
    ring
  obtain ⟨Φ, Φ1, st, o, im, ga⟩ := kept_in K0 U x1 w1 κ0 η0 τ0 hn (le_max_left _ _ : _ ≤ T) T0 (le_refl Z) Q1 track aim (fun t ht d hd => (moment_at t ht d hd).2.1)
    (D := {d | d ∈ Untimed.near K P (fun j => s' j (moment d)) δ}) (fun t ht d hd j => ((moment_at t ⟨ht.1, ht.2.trans TZ⟩ d hd).1 j).trans δ'δ) B hB
  refine ⟨Φ, Φ1, st, moment, fun d => (moment_in d).1, ?_, im, fun i => ?_⟩
  · have Φ0 : Φ ≠ 0 := fun h => by rw [h, norm_zero] at Φ1; exact zero_ne_one Φ1
    rw [chance_rest K0 _ Φ0, Φ1, one_pow, div_one]
    linarith
  · have o' : ‖miss (A i) (fun d => f i (moment d)) Φ‖ ^ 2 ≤ η := ga i
    rwa [miss_sq] at o'
end result


section law
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {m K : ℕ}

/-- **The total energy fixes the rest.** Let the system be driven by the energy `-c * A`, and let the whole be in a state in which nothing changes, up to `κ`. Let `A` be sharp in this state with the value `x`. Then there is a number `ν` near `x - u` such that the total energy `c * (u + ν - A)` and the energy of the clocks add up to zero in this state, up to `κ`. -/
theorem settled (W : Motion V) (A : V →L[ℂ] V) {c : ℝ} (c0 : 0 < c) (hW : ∀ x, HasDerivAt (fun t => W.go t x) (-Complex.I • (-(c : ℂ) • A x)) 0) {R : Fin m → V →L[ℂ] V} (hR : ∀ j, IsSelfAdjoint (R j)) {P κ θ b x : ℝ} (u : ℝ) (θ0 : 0 ≤ θ) (b0 : 0 ≤ b) (hb : ∀ l : Fin m → Fin K, ‖hung R (ladder K P l)‖ ≤ b)
    {Φ : Whole V m K} (one : ‖Φ‖ = 1) (st : Still (both W hR K P) κ Φ) (sq : ∑ l, ‖A (Φ l) - (x : ℂ) • Φ l‖ ^ 2 ≤ θ ^ 2) :
    ∃ ν : ℝ, |ν - (x - u)| ≤ θ + (b + κ) / c ∧ ∑ l, ‖((c * (u + ν) : ℝ) : ℂ) • Φ l - (c : ℂ) • A (Φ l) + hung R (ladder K P l) (Φ l)‖ ^ 2 ≤ κ ^ 2 := by
  obtain ⟨e, ⟨χ, hχ, d⟩, -⟩ := st
  have I0 : (-Complex.I) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have h : ∀ l, (e : ℂ) • Φ l + χ l = -(c : ℂ) • A (Φ l) + hung R (ladder K P l) (Φ l) := fun l => by
    have a := ((PiLp.proj 2 (fun _ : Fin m → Fin K => V) l : Whole V m K →L[ℂ] V).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) d
    have a' : HasDerivAt (fun t => (W.join (hung R (ladder K P l)) (hung_self hR _)).go t (Φ l)) (-Complex.I • ((e : ℂ) • Φ l + χ l)) 0 := a
    exact smul_right_injective V I0 (a'.unique (W.join_energy _ (hung_self hR _) (hW (Φ l))))
  have c1 : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  have k0 : 0 ≤ κ := (norm_nonneg _).trans hχ
  refine ⟨-(e / c) - u, ?_, ?_⟩
  · let X : Whole V m K := WithLp.toLp 2 fun l => A (Φ l) - (x : ℂ) • Φ l
    let Y : Whole V m K := WithLp.toLp 2 fun l => hung R (ladder K P l) (Φ l)
    have nX : ‖X‖ ≤ θ := by rw [← sq_le_sq₀ (norm_nonneg _) θ0, PiLp.norm_sq_eq_of_L2]; exact sq
    have nY : ‖Y‖ ≤ b := by
      rw [← sq_le_sq₀ (norm_nonneg _) b0, PiLp.norm_sq_eq_of_L2]
      have t : ∑ l, ‖Φ l‖ ^ 2 = 1 := by rw [← PiLp.norm_sq_eq_of_L2, one, one_pow]
      calc ∑ l, ‖Y l‖ ^ 2 ≤ ∑ l, b ^ 2 * ‖Φ l‖ ^ 2 := Finset.sum_le_sum fun l _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_of_opNorm_le _ (hb l) (Φ l)) 2
        _ = b ^ 2 := by rw [← Finset.mul_sum, t, mul_one]
    have q : ((-(e / c) - u - (x - u) : ℝ) : ℂ) • Φ = X - ((c⁻¹ : ℝ) : ℂ) • (Y - χ) := by
      ext l
      show ((-(e / c) - u - (x - u) : ℝ) : ℂ) • Φ l = (A (Φ l) - (x : ℂ) • Φ l) - ((c⁻¹ : ℝ) : ℂ) • (hung R (ladder K P l) (Φ l) - χ l)
      have h' : hung R (ladder K P l) (Φ l) - χ l = (e : ℂ) • Φ l + (c : ℂ) • A (Φ l) := by
        have := h l
        rw [neg_smul] at this
        rw [sub_eq_iff_eq_add, add_right_comm, this]
        abel
      rw [h', smul_add, smul_smul, smul_smul]
      push_cast
      rw [inv_mul_cancel₀ c1, one_smul]
      module
    have n := congrArg norm q
    rw [norm_smul, one, mul_one, Complex.norm_real, Real.norm_eq_abs] at n
    refine n.le.trans ((norm_sub_le _ _).trans (add_le_add nX ?_))
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr c0).le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add nY hχ)) (inv_pos.mpr c0).le
  · have q : ∀ l, ((c * (u + (-(e / c) - u)) : ℝ) : ℂ) • Φ l - (c : ℂ) • A (Φ l) + hung R (ladder K P l) (Φ l) = χ l := fun l => by
      have r : c * (u + (-(e / c) - u)) = -e := by field_simp; ring
      have := h l
      rw [r, Complex.ofReal_neg, neg_smul, sub_add_eq_add_sub, sub_eq_iff_eq_add]
      rw [neg_smul] at this
      rw [eq_comm, ← sub_eq_iff_eq_add'] at this
      rw [← this]
      abel
    rw [Finset.sum_congr rfl fun l _ => by rw [q l], ← PiLp.norm_sq_eq_of_L2]
    exact pow_le_pow_left₀ (norm_nonneg _) hχ 2

/-- A state on which the energy is nearly zero nearly stays the same. -/
theorem stands (B : V →L[ℂ] V) (hB : IsSelfAdjoint B) (x : V) (s : ℝ) : ‖(Followed.driven B hB).go s x - x‖ ≤ ‖B x‖ * |s| := by
  let W := Followed.driven B hB
  have d0 : HasDerivAt (fun t => W.go t x) (-Complex.I • B x) 0 := by
    have h := Followed.driven_moves B hB x 0
    rwa [(Followed.driven B hB).zero] at h
  have d : ∀ t, HasDerivAt (fun t => W.go t x) (W.go t (-Complex.I • B x)) t := fun t => by
    have a : HasDerivAt (fun r => W.go (r - t) x) (-Complex.I • B x) t := by
      have h := HasDerivAt.scomp t (g₁ := fun t => W.go t x) (h := fun r : ℝ => r - t) (g₁' := -Complex.I • B x) (by show HasDerivAt _ _ (t - t); rw [sub_self]; exact d0) ((hasDerivAt_id t).sub_const t)
      rwa [one_smul] at h
    have b := ((W.go t).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t a
    refine b.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    show W.go r x = W.go t (W.go (r - t) x)
    rw [← W.add, add_sub_cancel]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => W.go t x) (C := ‖B x‖) (s := Set.univ) (fun t _ => (d t).hasDerivWithinAt) (fun t _ => by rw [(W.go t).norm_map, norm_smul, norm_neg, Complex.norm_I, one_mul]) convex_univ (Set.mem_univ 0) (Set.mem_univ s)
  simpa only [W.zero, sub_zero, Real.norm_eq_abs] using h
end law

section total
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {m : ℕ}

/-- **The total energy.** The system has the energy `-c * A`. The number `x` is the value that `A` is given for the whole, and `ε` are the energies of the dials. Each of them counts with the rate of its clock. -/
noncomputable def account (A : V →L[ℂ] V) (R : Fin m → V →L[ℂ] V) (c x : ℝ) (ε : Fin m → ℝ) : V →L[ℂ] V := ((c * x : ℝ) : ℂ) • 1 - (c : ℂ) • A + hung R ε

theorem account_self {A : V →L[ℂ] V} (hA : IsSelfAdjoint A) {R : Fin m → V →L[ℂ] V} (hR : ∀ j, IsSelfAdjoint (R j)) (c x : ℝ) (ε : Fin m → ℝ) : IsSelfAdjoint (account A R c x ε) :=
  ((IsSelfAdjoint.smul (show IsSelfAdjoint ((c * x : ℝ) : ℂ) from Complex.conj_ofReal _) (IsSelfAdjoint.one _)).sub (IsSelfAdjoint.smul (show IsSelfAdjoint (c : ℂ) from Complex.conj_ofReal _) hA)).add (hung_self hR _)

/-- The motion that the total energy drives, for the system and all clocks. -/
noncomputable def lawful {A : V →L[ℂ] V} (hA : IsSelfAdjoint A) {R : Fin m → V →L[ℂ] V} (hR : ∀ j, IsSelfAdjoint (R j)) (c x : ℝ) (K : ℕ) (P : ℝ) : Motion (Whole V m K) := side fun l => Followed.driven (account A R c x (ladder K P l)) (account_self hA hR c x _)

theorem lawful_near {A : V →L[ℂ] V} (hA : IsSelfAdjoint A) {R : Fin m → V →L[ℂ] V} (hR : ∀ j, IsSelfAdjoint (R j)) (c x : ℝ) (K : ℕ) (P : ℝ) {κ : ℝ} (κ0 : 0 ≤ κ) {Φ : Whole V m K} (h : ∑ l, ‖account A R c x (ladder K P l) (Φ l)‖ ^ 2 ≤ κ ^ 2) (t : ℝ) : ‖(lawful hA hR c x K P).go t Φ - Φ‖ ≤ κ * |t| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2, mul_pow]
  refine (Finset.sum_le_sum fun l _ => ?_).trans ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h (sq_nonneg |t|)))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (stands _ (account_self hA hR c x _) (Φ l) t) 2

end total

/-- **A state without a time that has a given total energy.** Let the system be driven by the energy `-c * A` with a large number `c`, and let `A` have the value `a` in the history. For the whole a value `u` below `a` is given. Then there is a number `ν > 0` near `a - u`, and a state of the whole on which the total energy with `ν` is zero up to `κ`, so that nothing changes. In this state the clocks show their proper times for one common moment, no moment is special, and the `B i` have the values that belong to this moment. -/
theorem founded {m : ℕ} {I : Type*} [Fintype I] {r : Fin m → ℝ → ℝ} (cr : ∀ j, Continuous (r j)) (r0 : ∀ j t, 0 < r j t) (j₀ : Fin m) {f : I → ℝ → ℝ} (cf : ∀ i, Continuous (f i)) (f0 : ∀ i t, 0 ≤ f i t) {a u : ℝ} (a0 : 0 ≤ a) (room : u < a) {C : ℝ} (C0 : 0 ≤ C) {κ η δ τ : ℝ} (κ0 : 0 < κ) (η0 : 0 < η) (δ0 : 0 < δ) (τ0 : 0 ≤ τ) :
    ∃ P, 0 < P ∧ ∃ Z, 0 ≤ Z ∧ ∀ᶠ K : ℕ in atTop, ∃ e, 0 < e ∧ ∃ c₁ : ℝ, ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (W : Motion V) (v : V), ‖v‖ = 1 →
      ∀ (A : V →L[ℂ] V) (hA : IsSelfAdjoint A) (c : ℝ), c₁ ≤ c → (∀ x, HasDerivAt (fun t => W.go t x) (-Complex.I • (-(c : ℂ) • A x)) 0) →
      ∀ (R : Fin m → V →L[ℂ] V) (hR : ∀ j, IsSelfAdjoint (R j)) (B : I → V →L[ℂ] V), ‖A‖ ≤ C → (∀ j, ‖R j‖ ≤ C) → (∀ i, ‖B i‖ ≤ C) →
      (∀ t ∈ Set.Icc 0 Z, ‖A (W.go t v) - (a : ℂ) • W.go t v‖ ≤ e) → (∀ t ∈ Set.Icc 0 Z, ∀ j, ‖R j (W.go t v) - (r j t : ℂ) • W.go t v‖ ≤ e) → (∀ t ∈ Set.Icc 0 Z, ∀ i, ‖B i (W.go t v) - (f i t : ℂ) • W.go t v‖ ≤ e) →
      ∃ ν, 0 < ν ∧ |ν - (a - u)| ≤ η ∧ ∃ Φ : Whole V m K, ‖Φ‖ = 1 ∧ ∑ l, ‖account A R c (u + ν) (ladder K P l) (Φ l)‖ ^ 2 ≤ κ ^ 2 ∧ (∀ t, ‖(lawful hA hR c (u + ν) K P).go t Φ - Φ‖ ≤ κ * |t|) ∧
        ∃ moment : (Fin m → Fin K) → ℝ, (∀ d, 0 ≤ moment d) ∧ 1 - η ≤ chance {d | d ∈ Untimed.near K P (fun j => ∫ s in (0 : ℝ)..moment d, r j s) δ} Φ ∧ (∀ t, chance {d | |moment d - t| ≤ τ} Φ ≤ η) ∧
        ∀ i, ∑ d, ‖B i (dial Φ d) - (f i (moment d) : ℂ) • dial Φ d‖ ^ 2 ≤ η := by
  let η₂ := min η ((a - u) / 2)
  have η₂0 : 0 < η₂ := lt_min η0 (by linarith)
  let η' := min η ((η₂ / 2) ^ 2)
  have η'0 : 0 < η' := lt_min η0 (by positivity)
  let g : Option I → ℝ → ℝ := fun o => o.elim (fun _ => a) f
  obtain ⟨P, P0, Z, Z0, all⟩ := timeless cr r0 j₀ (f := g) (fun o => by cases o with | none => exact continuous_const | some i => exact cf i) (fun o t => by cases o with | none => exact a0 | some i => exact f0 i t) C κ0 η'0 δ0 τ0
  refine ⟨P, P0, Z, Z0, ?_⟩
  filter_upwards [all, eventually_gt_atTop 0] with K ⟨e, e0, all⟩ K0
  let F := ∑ l : Fin m → Fin K, ∑ j, ladder K P l j
  have ε0 : ∀ (l : Fin m → Fin K) j, 0 ≤ ladder K P l j := fun l j => div_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (Nat.cast_nonneg _)) P0.le
  have F0 : 0 ≤ F := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ => ε0 l j
  refine ⟨e, e0, 1 + 2 * (F * C + κ) / η₂, fun V _ _ _ W v v1 A hA c hc hW R hR B nA nR nB sA sR sB => ?_⟩
  have q0 : 0 ≤ 2 * (F * C + κ) / η₂ := by positivity
  have c0 : 0 < c := by linarith
  have hs : (F * C + κ) / c ≤ η₂ / 2 := by
    have h : 2 * (F * C + κ) / η₂ ≤ c := by linarith
    rw [div_le_iff₀ η₂0] at h
    rw [div_le_iff₀ c0]
    linarith
  obtain ⟨Φ, Φ1, st, moment, m0, near, spread, other⟩ := all V W v v1 R hR (fun o : Option I => o.elim A B)
    (fun o => by cases o with | none => exact nA | some i => exact nB i) sR (fun t ht o => by cases o with | none => exact sA t ht | some i => exact sB t ht i)
  have sharp : ∑ l, ‖A (Φ l) - (a : ℂ) • Φ l‖ ^ 2 ≤ (η₂ / 2) ^ 2 := by
    have h : ∑ d, ‖A (dial Φ d) - (a : ℂ) • dial Φ d‖ ^ 2 ≤ η' := other none
    rw [← miss_level K0, miss_sq]
    exact h.trans (min_le_right _ _)
  have hb : ∀ l : Fin m → Fin K, ‖hung R (ladder K P l)‖ ≤ F * C := fun l => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun l => ∑ j, ladder (m := m) K P l j) (fun l _ => Finset.sum_nonneg fun j _ => ε0 l j) (Finset.mem_univ l)) C0)))
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ε0 l j)]
    exact mul_le_mul_of_nonneg_left (nR j) (ε0 l j)
  obtain ⟨ν, hν, fixed⟩ := settled W A c0 hW hR u (by positivity : 0 ≤ η₂ / 2) (by positivity : 0 ≤ F * C) hb Φ1 st sharp
  have hν' : |ν - (a - u)| ≤ η₂ := hν.trans (by linarith)
  have fixed' : ∑ l, ‖account A R c (u + ν) (ladder K P l) (Φ l)‖ ^ 2 ≤ κ ^ 2 := by
    refine (Finset.sum_congr rfl fun l _ => ?_).trans_le fixed
    simp only [account, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
  refine ⟨ν, ?_, hν'.trans (min_le_left _ _), Φ, Φ1, fixed', lawful_near hA hR c _ K P κ0.le fixed', moment, m0, ?_, fun t => (spread t).trans (min_le_left _ _), fun i => (other (some i)).trans (min_le_left _ _)⟩
  · have := (abs_le.mp hν').1
    have : η₂ ≤ (a - u) / 2 := min_le_right _ _
    linarith
  · have : η' ≤ η := min_le_left _ _
    linarith [near]

#print axioms miss_sq
#print axioms miss_le
#print axioms miss_hands
#print axioms hands_far
#print axioms miss_along
#print axioms miss_level
#print axioms hung_self
#print axioms start_hands
#print axioms hands_moved
#print axioms time_moves
#print axioms hands_follow
#print axioms kept_in
#print axioms scales
#print axioms timeless
#print axioms settled
#print axioms stands
#print axioms account_self
#print axioms lawful_near
#print axioms founded
end Restful
