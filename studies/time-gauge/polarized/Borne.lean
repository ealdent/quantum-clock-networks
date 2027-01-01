import Loaded
import Resting

/- **A whole without a time, with clocks that bend space.** The file joins the results. The total energy of the waves and all clocks is given. It is the one that Einstein's equation gives for the whole, with the weight of the clocks. There is a state of the whole in which this equation holds, up to an error as small as one likes, so that nothing changes. In this state the clocks show their times in the bent spacetime for one common moment, and no moment is special. -/
namespace Borne
open Swaps hiding turn
open Mirror Weave Entries Glide Evolve Faithful Regained Adjoined Paced Applied Clocks Proper Superposed Dials Joined Stilled Capped Impartial Total Smallest Weighing Loaded
open Untimed (ladder ready reading)
open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

section motion
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (W : Motion V) (B : V →L[ℂ] V) (hB : IsSelfAdjoint B)

/-- A number that is added to the energy gives a phase and nothing else. -/
theorem join_number {B' : V →L[ℂ] V} (hB' : IsSelfAdjoint B') {r : ℝ} (e : B' = B + (r : ℂ) • 1) (s : ℝ) (x : V) : (W.join B' hB').go s x = Complex.exp (-Complex.I * (r * s : ℝ)) • (W.join B hB).go s x := by
  subst e
  rw [Motion.join_go, Motion.join_go, ← map_smul]
  congr 1
  refine W.obeys_one _ hB' (y := fun s => W.turned (B + (r : ℂ) • 1) s x) (y' := fun s => Complex.exp (-Complex.I * (r * s : ℝ)) • W.turned B s x) (W.turned_moves _ x) (fun t => ?_) (by simp only [Motion.turned_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_smul]) s
  have a : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * (r * s : ℝ))) (-Complex.I * r * Complex.exp (-Complex.I * (r * t : ℝ))) t := by
    have h : HasDerivAt (fun s : ℝ => ((r * s : ℝ) : ℂ)) (r : ℂ) t := by
      have h := ((hasDerivAt_id t).const_mul r).ofReal_comp
      rwa [mul_one] at h
    refine (h.const_mul (-Complex.I)).cexp.congr_deriv ?_
    ring
  refine (a.smul (W.turned_moves B x t)).congr_deriv ?_
  have n : W.seen (B + (r : ℂ) • 1) t (Complex.exp (-Complex.I * (r * t : ℝ)) • W.turned B t x) = Complex.exp (-Complex.I * (r * t : ℝ)) • W.seen B t (W.turned B t x) + (r : ℂ) • Complex.exp (-Complex.I * (r * t : ℝ)) • W.turned B t x := by
    rw [Motion.seen, Motion.seen, map_smul, ContinuousLinearMap.add_apply, map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_add, map_smul, map_smul, map_smul, W.back']
  rw [n]
  module

/-- If the motion with the added energy has a rate, so has the motion without it. -/
theorem join_back {x d : V} (h : HasDerivAt (fun t => (W.join B hB).go t x) (-Complex.I • d) 0) : HasDerivAt (fun t => W.go t x) (-Complex.I • (d - B x)) 0 := by
  have v := W.turned_moves B x 0
  rw [W.turned_zero, show W.seen B 0 x = B x by rw [Motion.seen, neg_zero, W.zero, W.zero]] at v
  have a : HasDerivAt (fun t => W.go t (W.turned B t x - x)) (-Complex.I • B x) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    rw [hasDerivAt_iff_tendsto_slope] at v
    have e : ∀ t, slope (fun t => W.go t (W.turned B t x - x)) 0 t = W.go t (slope (fun t => W.turned B t x) 0 t) := fun t => by
      simp only [slope, W.turned_zero, vsub_eq_sub, sub_self, map_zero, sub_zero]
      rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
    refine (tendsto_congr e).mpr (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
    have b := ((W.flows (-Complex.I • B x)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have p := tendsto_iff_norm_sub_tendsto_zero.mp v
    have q := tendsto_iff_norm_sub_tendsto_zero.mp b
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) (by simpa only [W.zero, add_zero] using p.add q)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (W.go t (-Complex.I • B x)) _).trans ?_
    rw [← map_sub, (W.go t).norm_map]
  refine ((h.sub a).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by rw [smul_sub])
  show W.go t x = W.go t (W.turned B t x) - W.go t (W.turned B t x - x)
  rw [map_sub, sub_sub_cancel]
end motion

/-- **The state is found in a history with sharp clocks.** Here `N t` has the readings that belong to the moment `t`, and `a d` is the moment that belongs to the reading `d`. The `B i` are any questions whose answers are small in the history. -/
theorem kept_by {m K : ℕ} {I : Type*} [Fintype I] (K0 : 0 < K) (U : Motion (World (Fin m → Fin K))) {x : World (Fin m → Fin K)} (x1 : ‖x‖ = 1) {θ : ℝ → Fin m → ℝ} {w : ℝ → Space} (w1 : ∀ t, ‖w t‖ = 1) {κ η τ : ℝ} (κ0 : 0 < κ) (η0 : 0 < η) (τ0 : 0 ≤ τ) {n : ℕ} (hn : 8 / η < n) {T Z Q : ℝ}
    (hT : long (min κ (η / (16 * (4 * n * (τ + 1))))) (min η ((η / 8) ^ 2)) 1 (Fintype.card (Option (I ⊕ Fin n))) ≤ T) (T0 : 0 ≤ T) (hZ : T + 4 * n * (τ + 1) ≤ Z) (Q1 : 1 ≤ Q)
    (track : ∀ t ∈ Set.Icc 0 Z, ‖U.go t x - hands K (θ t) (w t)‖ ≤ 1 / (8 * Q * (Z + 1))) {N : ℝ → Set (Fin m → Fin K)} (aim : ∀ t ∈ Set.Icc 0 Z, ‖out (N t) (hands K (θ t) (w t))‖ ≤ 1 / (8 * Q * (Z + 1)))
    {a : (Fin m → Fin K) → ℝ} (ha : ∀ t ∈ Set.Icc 0 Z, ∀ d ∈ N t, |a d - t| ≤ 1 / (2 * (Z + 1))) {D : Set (Fin m → Fin K)} (hD : ∀ t ∈ Set.Icc 0 T, N t ⊆ D)
    (B : I → World (Fin m → Fin K) →L[ℂ] World (Fin m → Fin K)) (hB : ∀ i, ∫ t in (0 : ℝ)..T, ‖B i (U.go t x)‖ ^ 2 ≤ 1) :
    ∃ Φ : World (Fin m → Fin K), ‖Φ‖ = 1 ∧ Still U κ Φ ∧ ‖out D Φ‖ ^ 2 ≤ η ∧ (∀ z, chance {d | |a d - z| ≤ τ} Φ ≤ η) ∧ ∀ i, ‖B i Φ‖ ^ 2 ≤ η := by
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
  let A : World (Fin m → Fin K) →L[ℂ] World (Fin m → Fin K) := (out D).mkContinuous 1 fun Ψ => by rw [one_mul]; exact out_le K0 D Ψ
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

section value
variable {L : Type*} [Fintype L] {m : ℕ} {b : ℝ} (hb : 1 / 2 < b)

/-- An operator on each part that is not longer than `r` is not longer than `r` on the whole. -/
theorem many_le {A : L → Space →L[ℂ] Space} {r : ℝ} (r0 : 0 ≤ r) (h : ∀ l, ‖A l‖ ≤ r) (Ψ : World L) : ‖many A Ψ‖ ≤ r * ‖Ψ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((A l).le_of_opNorm_le (h l) (Ψ l)) 2

/-- **The value of the total energy fixes what the waves leave of the angle.** Let a state be still, up to `κ`, with the value `e`. Then the factor `e ^ (-E)` of the waves is sharp in it, and its value belongs to `e`. -/
theorem value {q w E κ r c : ℝ} (c0 : 0 < c) (ε : L → Fin m → ℝ) (p : Fin m → Station) (N : ℕ) (Λ Q : ℝ) (bound : ∀ l, ‖held hb q w (ε l) p N Λ Q c + ((c * E : ℝ) : ℂ) • 1‖ ≤ r) {Φ : World L} (one : ‖Φ‖ = 1) (st : Still (moving hb q w ε p N Λ Q c) κ Φ) (r0 : 0 ≤ r) (small : (κ + r) / c ≤ 1 / 2) :
    ∃ e : ℝ, (∀ s : ℝ, ‖(moving hb q w ε p N Λ Q c).go s Φ - Complex.exp (-Complex.I * (e * s : ℝ)) • Φ‖ ≤ κ * |s|) ∧ ‖many (fun _ => fall) Φ - (Real.exp (-(e / c + E)) : ℂ) • Φ‖ ≤ 2 * ((κ + r) / c) := by
  obtain ⟨e, ⟨χ, hχ, d⟩, all⟩ := st
  refine ⟨e, all, ?_⟩
  let R : L → Space →L[ℂ] Space := fun l => held hb q w (ε l) p N Λ Q c + ((c * E : ℝ) : ℂ) • 1
  let χ' : World L := ((c⁻¹ : ℝ) : ℂ) • (χ - many R Φ)
  have n : ‖χ'‖ ≤ (κ + r) / c := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr c0).le, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hχ ?_)) (inv_pos.mpr c0).le
    have := many_le r0 bound Φ
    rwa [one, mul_one] at this
  have h : ∀ l, HasDerivAt (fun t => time t (Φ l)) (-Complex.I • (((e / c + E : ℝ) : ℂ) • Φ l + χ' l)) 0 := fun l => by
    have a := ((PiLp.proj 2 (fun _ : L => Space) l : World L →L[ℂ] Space).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) d
    have a' : HasDerivAt (fun t => ((waves c).join (held hb q w (ε l) p N Λ Q c) (held_self hb q w (ε l) p N Λ Q c)).go t (Φ l)) (-Complex.I • ((e : ℂ) • Φ l + χ l)) 0 := a
    have j := join_back (waves c) _ _ a'
    have j' : HasDerivAt (fun t => time (c * t) (Φ l)) (-Complex.I • ((e : ℂ) • Φ l + χ l - held hb q w (ε l) p N Λ Q c (Φ l))) (c⁻¹ * 0) := by rw [mul_zero]; exact j
    have s : HasDerivAt (fun t : ℝ => c⁻¹ * t) c⁻¹ 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c⁻¹
    have k := HasDerivAt.scomp (0 : ℝ) (g₁ := fun t => time (c * t) (Φ l)) (h := fun t : ℝ => c⁻¹ * t) j' s
    refine (k.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · show time t (Φ l) = time (c * (c⁻¹ * t)) (Φ l)
      rw [mul_inv_cancel_left₀ c0.ne']
    · show _ = -Complex.I • (((e / c + E : ℝ) : ℂ) • Φ l + ((c⁻¹ : ℝ) : ℂ) • (χ l - (held hb q w (ε l) p N Λ Q c + ((c * E : ℝ) : ℂ) • 1) (Φ l)))
      rw [← Complex.coe_smul, smul_comm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
      congr 1
      have u : ((e / c + E : ℝ) : ℂ) = ((c⁻¹ : ℝ) : ℂ) * ((e : ℂ) + ((c * E : ℝ) : ℂ)) := by
        rw [← Complex.ofReal_add, ← Complex.ofReal_mul]
        congr 1
        field_simp
      rw [u]
      module
  exact (Damped.valued_whole h one (n.trans small)).trans (mul_le_mul_of_nonneg_left n (by norm_num))

/-- **The rest mass far away can be chosen so that Einstein's equation holds.** With the number `w` that belongs to the value `e`, the state does not change at all, up to the errors. -/
theorem retuned {q E e c κ θ F : ℝ} (q0 : 0 < q) (c0 : 0 < c) {ε : L → Fin m → ℝ} {p : Fin m → Station} (f0 : ∀ l, 0 ≤ beyond (ε l) p) (fF : ∀ l, beyond (ε l) p ≤ F) (N : ℕ) (Λ Q : ℝ) {Φ : World L} (one : ‖Φ‖ = 1)
    (st : ∀ s : ℝ, ‖(moving hb q (q * Real.exp (-E)) ε p N Λ Q c).go s Φ - Complex.exp (-Complex.I * (e * s : ℝ)) • Φ‖ ≤ κ * |s|) (near : |Real.exp (-(e / c + E)) - Real.exp (-E)| ≤ θ) (half : θ ≤ Real.exp (-E) / 2) (s : ℝ) :
    ‖(moving hb q (q * Real.exp (-(e / c + E))) ε p N Λ Q c).go s Φ - Φ‖ ≤ (κ + 2 * F * Real.exp (2 * E) / q * θ) * |s| := by
  set y := e / c + E
  have F0 : ∀ _ : L, 0 ≤ F := fun l => (f0 l).trans (fF l)
  let r : L → ℝ := fun l => c * (Real.log (q * Real.exp (-y) + beyond (ε l) p / c) - Real.log (q * Real.exp (-E) + beyond (ε l) p / c))
  have rl : ∀ l, |r l + e| ≤ 2 * F * Real.exp (2 * E) / q * θ := fun l => by
    set f := beyond (ε l) p
    have lg : ∀ x : ℝ, Real.log (q * Real.exp (-x) + f / c) = Real.log q - x + Real.log (1 + f * Real.exp x / (q * c)) := fun x => by
      have z0 : 0 ≤ f * Real.exp x / (q * c) := div_nonneg (mul_nonneg (f0 l) (Real.exp_pos _).le) (by positivity)
      have e' : q * Real.exp (-x) + f / c = q * Real.exp (-x) * (1 + f * Real.exp x / (q * c)) := by rw [Real.exp_neg]; field_simp
      rw [e', Real.log_mul (by positivity) (by positivity), Real.log_mul q0.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have g : r l + e = c * (Real.log (1 + f * Real.exp y / (q * c)) - Real.log (1 + f * Real.exp E / (q * c))) := by
      simp only [r]
      rw [lg, lg]
      simp only [y]
      field_simp
      ring
    rw [g, abs_mul, abs_of_pos c0]
    have z : ∀ x : ℝ, 0 ≤ f * Real.exp x / (q * c) := fun x => div_nonneg (mul_nonneg (f0 l) (Real.exp_pos _).le) (by positivity)
    refine (mul_le_mul_of_nonneg_left (log_apart (z y) (z E)) c0.le).trans ?_
    have a1 : f * Real.exp y / (q * c) - f * Real.exp E / (q * c) = f / (q * c) * (Real.exp y * Real.exp E * (Real.exp (-E) - Real.exp (-y))) := by
      have : Real.exp y * Real.exp E * (Real.exp (-E) - Real.exp (-y)) = Real.exp y - Real.exp E := by rw [Real.exp_neg, Real.exp_neg]; field_simp
      rw [this]
      ring
    have big : Real.exp y ≤ 2 * Real.exp E := by
      have l1 := (abs_le.mp near).1
      have l2 : Real.exp (-E) / 2 ≤ Real.exp (-y) := by linarith
      rw [Real.exp_neg, Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos _)] at l2
      refine l2.trans_eq ?_
      field_simp
    rw [a1, abs_mul, abs_of_nonneg (div_nonneg (f0 l) (mul_pos q0 c0).le), abs_mul, abs_of_pos (mul_pos (Real.exp_pos y) (Real.exp_pos E)), abs_sub_comm]
    calc c * (f / (q * c) * (Real.exp y * Real.exp E * |Real.exp (-y) - Real.exp (-E)|)) = f / q * (Real.exp y * Real.exp E * |Real.exp (-y) - Real.exp (-E)|) := by field_simp
      _ ≤ F / q * (2 * Real.exp E * Real.exp E * θ) := by
        have t0 : 0 ≤ θ := (abs_nonneg _).trans near
        have := F0 l
        refine mul_le_mul (div_le_div_of_nonneg_right (fF l) q0.le) (mul_le_mul (mul_le_mul_of_nonneg_right big (Real.exp_pos _).le) near (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by rw [two_mul E, Real.exp_add]; ring
  have go : ∀ l, (moving hb q (q * Real.exp (-y)) ε p N Λ Q c).go s Φ l = Complex.exp (-Complex.I * (r l * s : ℝ)) • (moving hb q (q * Real.exp (-E)) ε p N Λ Q c).go s Φ l := fun l =>
    join_number (waves c) _ (held_self hb q (q * Real.exp (-E)) (ε l) p N Λ Q c) (held_self hb q (q * Real.exp (-y)) (ε l) p N Λ Q c) (by
      rw [held, held, add_assoc, ← add_smul, ← Complex.ofReal_add]
      congr 4
      simp only [r]
      ring) s (Φ l)
  let V₁ : World L := WithLp.toLp 2 fun l => Complex.exp (-Complex.I * (r l * s : ℝ)) • ((moving hb q (q * Real.exp (-E)) ε p N Λ Q c).go s Φ - Complex.exp (-Complex.I * (e * s : ℝ)) • Φ) l
  let V₂ : World L := WithLp.toLp 2 fun l => (Complex.exp (-Complex.I * ((r l + e) * s : ℝ)) - 1) • Φ l
  have split : (moving hb q (q * Real.exp (-y)) ε p N Λ Q c).go s Φ - Φ = V₁ + V₂ := by
    ext l
    show (moving hb q (q * Real.exp (-y)) ε p N Λ Q c).go s Φ l - Φ l = Complex.exp (-Complex.I * (r l * s : ℝ)) • ((moving hb q (q * Real.exp (-E)) ε p N Λ Q c).go s Φ l - Complex.exp (-Complex.I * (e * s : ℝ)) • Φ l) + (Complex.exp (-Complex.I * ((r l + e) * s : ℝ)) - 1) • Φ l
    have m : Complex.exp (-Complex.I * ((r l + e) * s : ℝ)) = Complex.exp (-Complex.I * (r l * s : ℝ)) * Complex.exp (-Complex.I * (e * s : ℝ)) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [go, m]
    module
  have phase : ∀ x : ℝ, ‖Complex.exp (-Complex.I * (x : ℝ))‖ = 1 := fun x => by
    rw [show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have n₁ : ‖V₁‖ ≤ κ * |s| := by
    refine le_trans (le_of_eq ?_) (st s)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun l _ => ?_
    show ‖Complex.exp (-Complex.I * (r l * s : ℝ)) • _‖ ^ 2 = _
    rw [norm_smul, phase, one_mul]
  have L0 : Nonempty L := by
    by_contra no
    rw [not_nonempty_iff] at no
    have z : Φ = 0 := by ext l; exact (no.false l).elim
    rw [z, norm_zero] at one
    exact zero_ne_one one
  have G0 : 0 ≤ 2 * F * Real.exp (2 * E) / q * θ := (abs_nonneg _).trans (rl L0.some)
  have n₂ : ‖V₂‖ ≤ 2 * F * Real.exp (2 * E) / q * θ * |s| := by
    rw [← mul_one (_ * |s|), ← one, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    show ‖(Complex.exp (-Complex.I * ((r l + e) * s : ℝ)) - 1) • Φ l‖ ^ 2 ≤ _
    rw [norm_smul, mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
    have x : -Complex.I * (((r l + e) * s : ℝ) : ℂ) = ((-((r l + e) * s) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [x]
    refine (phase_near _).trans ?_
    rw [abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_right (rl l) (abs_nonneg _)
  rw [split, add_mul]
  exact (norm_add_le _ _).trans (add_le_add n₁ n₂)
end value

section result
/-- **A clock with a positive rate tells the moment.** -/
theorem tells {r : ℝ → ℝ} (c : Continuous r) (pos : ∀ t, 0 < r t) {T e : ℝ} (T0 : 0 ≤ T) (e0 : 0 < e) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T, |(∫ s in (0 : ℝ)..t', r s) - ∫ s in (0 : ℝ)..t, r s| ≤ 2 * δ → |t' - t| ≤ e := by
  obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := 0) (b := T)).exists_isMinOn (Set.nonempty_Icc.mpr T0) c.continuousOn
  set μ := r x
  have μ0 : 0 < μ := pos x
  have low : ∀ a ∈ Set.Icc 0 T, ∀ b ∈ Set.Icc 0 T, a ≤ b → μ * (b - a) ≤ (∫ s in (0 : ℝ)..b, r s) - ∫ s in (0 : ℝ)..a, r s := fun a ha b hb ab => by
    rw [intervalIntegral.integral_interval_sub_left (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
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

variable {m : ℕ} {b : ℝ} (hb : 1 / 2 < b) {I : Type*} [Fintype I]

/-- The question whether the factor of the waves has the value `x`, with a large weight `M`. -/
noncomputable def strict {L : Type*} [Fintype L] (M x : ℝ) : World L →L[ℂ] World L := (M : ℂ) • (many (fun _ => fall) - (x : ℂ) • 1)

theorem strict_hands {K : ℕ} (K0 : 0 < K) (M x : ℝ) (θ : Fin m → ℝ) (v : Space) : ‖strict M x (hands K θ v)‖ = |M| * ‖fall v - (x : ℂ) • v‖ := by
  have e : strict M x (hands K θ v) = (M : ℂ) • hands K θ (fall v - (x : ℂ) • v) := by
    ext l
    have h : ∀ w : Space, hands K θ w l = (∏ j, (((√K)⁻¹ : ℝ) : ℂ) * turn (-(l j * θ j))) • w := fun _ => rfl
    show (M : ℂ) • (fall (hands K θ v l) - (x : ℂ) • hands K θ v l) = (M : ℂ) • hands K θ (fall v - (x : ℂ) • v) l
    rw [h, h, map_smul, smul_comm (x : ℂ), ← smul_sub]
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, hands_norm K0]

theorem strict_le {L : Type*} [Fintype L] (M x : ℝ) (Ψ : World L) : ‖strict M x Ψ‖ ≤ |M| * (1 + |x|) * ‖Ψ‖ := by
  have a := many_le (L := L) (A := fun _ => fall) zero_le_one (fun _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by rw [one_mul]; exact Deficit.damp_short zero_le_one y) Ψ
  show ‖(M : ℂ) • (many (fun _ => fall) Ψ - (x : ℂ) • Ψ)‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, add_mul]
  exact add_le_add a le_rfl

/-- The operator of the clocks is bounded for all scales, apart from its value for the rest masses. -/
theorem held_bound {q c a F : ℝ} (E : ℝ) (q0 : 0 < q) (c1 : 1 ≤ c) {ε : Fin m → ℝ} (ε0 : ∀ j, 0 ≤ ε j) (p : Fin m → Station) (N : ℕ) (Λ : ℝ) {Q : ℝ} (Q1 : 1 ≤ Q) (hA : (∑ j, |ε j|) * Q ≤ a) (small : 2 * a ≤ q * c) (fF : beyond ε p ≤ F) :
    ‖held hb q (q * Real.exp (-E)) ε p N Λ Q c + ((c * E : ℝ) : ℂ) • 1‖ ≤ 2 * a ^ 2 / q ^ 2 + (F * (q⁻¹ * Real.exp E)) ^ 2 + F * (q⁻¹ * Real.exp E) + q⁻¹ * a := by
  have h := held_near hb E q0 (by linarith) ε0 p N Λ Q1 hA small
  set A := Loaded.near hb ε p N Λ Q c
  set f := beyond ε p * (q⁻¹ * Real.exp E)
  have b0 : 0 ≤ beyond ε p := Finset.sum_nonneg fun j _ => mul_nonneg (ε0 j) (remote_nonneg _)
  have f0 : 0 ≤ f := mul_nonneg b0 (by positivity)
  have f1 : f ≤ F * (q⁻¹ * Real.exp E) := mul_le_mul_of_nonneg_right fF (by positivity)
  have e : held hb q (q * Real.exp (-E)) ε p N Λ Q c + ((c * E : ℝ) : ℂ) • 1 = (held hb q (q * Real.exp (-E)) ε p N Λ Q c - (((-(c * E) + f : ℝ) : ℂ) • 1 + ((q⁻¹ : ℝ) : ℂ) • A)) + ((f : ℂ) • 1 + ((q⁻¹ : ℝ) : ℂ) • A) := by
    rw [Complex.ofReal_add, Complex.ofReal_neg, add_smul, neg_smul]
    abel
  rw [e]
  have n1 : ‖(f : ℂ) • (1 : Space →L[ℂ] Space)‖ ≤ f := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg f0]
    exact mul_le_of_le_one_right f0 ContinuousLinearMap.norm_id_le
  have n2 : ‖((q⁻¹ : ℝ) : ℂ) • A‖ ≤ q⁻¹ * a := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr q0).le]
    exact mul_le_mul_of_nonneg_left ((near_le hb ε p N Λ Q1 c).trans hA) (inv_pos.mpr q0).le
  have n3 : (2 * a ^ 2 / q ^ 2 + f ^ 2) / c ≤ 2 * a ^ 2 / q ^ 2 + (F * (q⁻¹ * Real.exp E)) ^ 2 := (div_le_self (by positivity) c1).trans (add_le_add_left (pow_le_pow_left₀ f0 f1 2) _)
  refine (norm_add_le _ _).trans ((add_le_add (h.trans n3) ((norm_add_le _ _).trans (add_le_add (n1.trans f1) n2))).trans_eq ?_)
  ring

/-- **The rest mass far away.** In a still state in which the factor of the waves is sharp enough, there is a rest mass far away such that the law does not change the state. It is nearly the one that Einstein's equation gives for the waves and the rest masses on the axis. -/
theorem balanced {L : Type*} [Fintype L] {q E left κ η θ c a F Q : ℝ} (q0 : 0 < q) (room : left < q * Real.exp (-E)) (κ0 : 0 < κ) (c1 : 1 ≤ c) (Q1 : 1 ≤ Q) (F0 : 0 ≤ F) (a0 : 0 ≤ a) {ε : L → Fin m → ℝ} (ε0 : ∀ l j, 0 ≤ ε l j) {p : Fin m → Station} (fF : ∀ l, beyond (ε l) p ≤ F) (hA : ∀ l, (∑ j, |ε l j|) * Q ≤ a) (small : 2 * a ≤ q * c)
    (θ0 : 0 < θ) (θ1 : θ ≤ η / q) (θ2 : θ ≤ (q * Real.exp (-E) - left) / (2 * q)) (θ3 : θ ≤ Real.exp (-E) / 2) (θ4 : θ ≤ κ * q / (2 * F * Real.exp (2 * E) + 1))
    (large : (κ + (2 * a ^ 2 / q ^ 2 + (F * (q⁻¹ * Real.exp E)) ^ 2 + F * (q⁻¹ * Real.exp E) + q⁻¹ * a)) * (2 + 4 / θ) ≤ c) (N : ℕ) (Λ : ℝ) {Φ : World L} (one : ‖Φ‖ = 1) (st : Still (moving hb q (q * Real.exp (-E)) ε p N Λ Q c) κ Φ) (sq : ‖many (fun _ => fall) Φ - (Real.exp (-E) : ℂ) • Φ‖ ≤ θ / 2) :
    ∃ ν, 0 < ν ∧ |ν - (q * Real.exp (-E) - left)| ≤ η ∧ ∀ s, ‖(law hb q left ν ε p N Λ Q c).go s Φ - Φ‖ ≤ 2 * κ * |s| := by
  have c0 : 0 < c := by linarith
  have be0 : ∀ l, 0 ≤ beyond (ε l) p := fun l => Finset.sum_nonneg fun j _ => mul_nonneg (ε0 l j) (remote_nonneg _)
  set r := 2 * a ^ 2 / q ^ 2 + (F * (q⁻¹ * Real.exp E)) ^ 2 + F * (q⁻¹ * Real.exp E) + q⁻¹ * a
  have r0 : 0 ≤ r := by positivity
  have rate : (κ + r) / c ≤ 1 / 2 ∧ 2 * ((κ + r) / c) ≤ θ / 2 := by
    have s0 : 0 ≤ κ + r := add_nonneg κ0.le r0
    have e1 : (κ + r) * (2 + 4 / θ) = 2 * (κ + r) + 4 * (κ + r) / θ := by ring
    rw [e1] at large
    have p1 : 0 ≤ 4 * (κ + r) / θ := by positivity
    refine ⟨by rw [div_le_iff₀ c0]; linarith, ?_⟩
    have p2 : 4 * (κ + r) / θ ≤ c := by linarith
    rw [div_le_iff₀ θ0] at p2
    rw [mul_div_assoc', div_le_iff₀ c0]
    linarith
  obtain ⟨val, still, fix⟩ := value hb c0 ε p N Λ Q (fun l => held_bound hb E q0 c1 (ε0 l) p N Λ Q1 (hA l) small (fF l)) one st r0 rate.1
  have near' : |Real.exp (-(val / c + E)) - Real.exp (-E)| ≤ θ := by
    have e1 : ((Real.exp (-(val / c + E)) - Real.exp (-E) : ℝ) : ℂ) • Φ = (many (fun _ => fall) Φ - (Real.exp (-E) : ℂ) • Φ) - (many (fun _ => fall) Φ - (Real.exp (-(val / c + E)) : ℂ) • Φ) := by
      rw [Complex.ofReal_sub, sub_smul]
      abel
    have e2 := congrArg norm e1
    rw [norm_smul, one, mul_one, Complex.norm_real, Real.norm_eq_abs] at e2
    exact e2.le.trans ((norm_sub_le _ _).trans (by linarith [sq, fix.trans rate.2]))
  rw [le_div_iff₀ q0] at θ1
  rw [le_div_iff₀ (by positivity)] at θ2
  rw [le_div_iff₀ (by positivity)] at θ4
  have nq : |q * Real.exp (-(val / c + E)) - q * Real.exp (-E)| ≤ q * θ := by
    rw [← mul_sub, abs_mul, abs_of_pos q0]
    exact mul_le_mul_of_nonneg_left near' q0.le
  refine ⟨q * Real.exp (-(val / c + E)) - left, ?_, ?_, fun s => ?_⟩
  · have := (abs_le.mp nq).1
    linarith
  · rw [sub_sub_sub_cancel_right]
    exact nq.trans (by linarith)
  · have h := retuned hb q0 c0 (ε := ε) (p := p) be0 fF N Λ Q one still near' θ3 s
    rw [law, add_sub_cancel]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    have h1 : 2 * F * Real.exp (2 * E) / q * θ ≤ κ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ q0]
      nlinarith
    linarith

/-- **The rate at a further place, in the history.** The clocks tell the moment, and the rate there is the one at this moment. -/
theorem asked {K : ℕ} (K0 : 0 < K) (U : Motion (World (Fin m → Fin K))) {x₀ : World (Fin m → Fin K)} {θ : ℝ → Fin m → ℝ} (N : ℕ) (Λ ρ c : ℝ) (v : Space) {z : ℝ → ℂ} (z1 : ∀ t, ‖z t‖ = 1) (w1 : ∀ t, ‖z t • time (c * t) v‖ = 1) {T Z Q : ℝ} (T0 : 0 ≤ T) (TZ : T ≤ Z) (Q1 : 1 ≤ Q)
    (track : ∀ t ∈ Set.Icc 0 Z, ‖U.go t x₀ - hands K (θ t) (z t • time (c * t) v)‖ ≤ 1 / (8 * Q * (Z + 1))) {D : ℝ → Set (Fin m → Fin K)} (aim : ∀ t ∈ Set.Icc 0 Z, ‖out (D t) (hands K (θ t) (z t • time (c * t) v))‖ ≤ 1 / (8 * Q * (Z + 1)))
    {f : (Fin m → Fin K) → ℝ} (hf : ∀ d, 0 ≤ f d ∧ f d ≤ Q) {r : ℝ → ℝ} (cr : Continuous r) (hr : ∀ t ∈ Set.Icc 0 T, 0 ≤ r t ∧ r t ≤ Q) (fr : ∀ t ∈ Set.Icc 0 T, ∀ d ∈ D t, |f d - r t| ≤ 1 / (4 * (Z + 1)))
    (less : ∫ t in (0 : ℝ)..T, ‖(waves c).seen (pointer hb N Λ Q ρ c) t v - (r t : ℂ) • v‖ ≤ 1 / (16 * Q)) (B : World (Fin m → Fin K) →L[ℂ] World (Fin m → Fin K)) (hB : ∀ Ψ, B Ψ = gap (pointer hb N Λ Q ρ c) f Ψ) :
    ∫ t in (0 : ℝ)..T, ‖B (U.go t x₀)‖ ^ 2 ≤ 1 := by
  let h : ℝ → ℝ := fun t => ‖(waves c).seen (pointer hb N Λ Q ρ c) t v - (r t : ℂ) • v‖
  have ch : Continuous h := (((waves c).seen_flows _ continuous_const).sub ((Complex.continuous_ofReal.comp cr).smul continuous_const)).norm
  have hh : ∀ t, ‖pointer hb N Λ Q ρ c (z t • time (c * t) v) - (r t : ℂ) • z t • time (c * t) v‖ = h t := fun t => by
    show _ = ‖time (c * -t) (pointer hb N Λ Q ρ c (time (c * t) v)) - (r t : ℂ) • v‖
    rw [map_smul, smul_comm (r t : ℂ), ← smul_sub, norm_smul, z1, one_mul, ← (time (c * t)).norm_map (time (c * -t) _ - _), map_sub, map_smul, ← time_add, show c * t + c * -t = 0 by ring, time_zero]
  have i1 := intervalIntegral.integral_mono_on (μ := volume) (g := fun t => 8 * Q * h t + (4 * (1 / (4 * (Z + 1))) ^ 2 + 12 * Q ^ 2 * (1 / (8 * Q * (Z + 1))) ^ 2)) T0 (((B.continuous.comp (U.flows x₀)).norm.pow 2).intervalIntegrable 0 T) (((continuous_const.mul ch).add continuous_const).intervalIntegrable 0 T) fun t ht => by
      show ‖B (U.go t x₀)‖ ^ 2 ≤ _
      rw [hB]
      exact gap_along K0 (cap_le (zero_le_one.trans Q1) _) hf (hr t ht) (fr t ht) (w1 t) (hh t) (aim t ⟨ht.1, ht.2.trans TZ⟩) (track t ⟨ht.1, ht.2.trans TZ⟩)
  rw [intervalIntegral.integral_add ((continuous_const.mul ch).intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at i1
  exact i1.trans (budget T0 TZ Q1 less).1

/-- What the waves leave of the angle does not change in time. -/
theorem fall_time (t x : ℝ) (z : ℂ) (hz : ‖z‖ = 1) (v : Space) : ‖fall (z • time t v) - (x : ℂ) • z • time t v‖ = ‖fall v - (x : ℂ) • v‖ := by
  have e : fall (time t v) = time t (fall v) := Damped.damp_time zero_le_one t v
  rw [map_smul, smul_comm (x : ℂ), ← smul_sub, norm_smul, hz, one_mul, e, ← map_smul, ← map_sub, (time t).norm_map]

omit [Fintype I] in
/-- **The moment that belongs to a joint reading of the clocks.** -/
theorem timed {K : ℕ} {P Z δ' : ℝ} {a : Fin m → ℝ → ℝ} {r : I → ℝ → ℝ} (j₀ : Fin m) (Z0 : 0 ≤ Z) (close : ∀ t ∈ Set.Icc 0 (Z + 1), ∀ t' ∈ Set.Icc 0 (Z + 1), |a j₀ t' - a j₀ t| ≤ 2 * δ' → |t' - t| ≤ 1 / (2 * (Z + 1)) ∧ ∀ i, |r i t' - r i t| ≤ 1 / (4 * (Z + 1))) :
    ∃ moment : (Fin m → Fin K) → ℝ, (∀ d, moment d ∈ Set.Icc 0 (Z + 1)) ∧ ∀ t ∈ Set.Icc 0 Z, ∀ d ∈ Untimed.near K P (fun j => a j t) δ', d ∈ Untimed.near K P (fun j => a j (moment d)) δ' ∧ |moment d - t| ≤ 1 / (2 * (Z + 1)) ∧ ∀ i, |r i (moment d) - r i t| ≤ 1 / (4 * (Z + 1)) := by
  classical
  -- the moment for a joint reading
  let some' := fun d : Fin m → Fin K => ∃ t ∈ Set.Icc 0 (Z + 1), d ∈ Untimed.near K P (fun j => a j t) δ'
  let moment : (Fin m → Fin K) → ℝ := fun d => if h : some' d then h.choose else 0
  have moment_in : ∀ d, moment d ∈ Set.Icc 0 (Z + 1) := fun d => by
    by_cases h : some' d
    · simp only [moment, dif_pos h]; exact h.choose_spec.1
    · simp only [moment, dif_neg h]; exact ⟨le_rfl, by linarith⟩
  have moment_at : ∀ t ∈ Set.Icc 0 Z, ∀ d ∈ Untimed.near K P (fun j => a j t) δ', d ∈ Untimed.near K P (fun j => a j (moment d)) δ' ∧ |moment d - t| ≤ 1 / (2 * (Z + 1)) ∧ ∀ i, |r i (moment d) - r i t| ≤ 1 / (4 * (Z + 1)) := fun t ht d hd => by
    have ht' : t ∈ Set.Icc 0 (Z + 1) := ⟨ht.1, by linarith [ht.2]⟩
    have h : some' d := ⟨t, ht', hd⟩
    have q : d ∈ Untimed.near K P (fun j => a j (moment d)) δ' := by
      simp only [moment, dif_pos h]; exact h.choose_spec.2
    refine ⟨q, close t ht' _ (moment_in d) ?_⟩
    have h1 := hd j₀
    have h2 := q j₀
    rw [abs_sub_comm] at h2
    calc _ = |(a j₀ (moment d) - reading K P (d j₀)) + (reading K P (d j₀) - a j₀ t)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  exact ⟨moment, moment_in, moment_at⟩

variable {S : Type*} [Fintype S] {u : S → ℝ → Waves} {M : S → Bool → Bool → ℝ → ℂ} {E : S → ℝ} {H γ : S → ℝ → ℝ → ℝ} (g : ∀ k, Known (u k) (M k) (E k) (H k) (γ k))
  {q : S → ℝ} (q0 : ∀ k, 0 < q k) {left : ℝ} (room : ∀ k, left < q k * Real.exp (-E k)) {p : Fin m → Station} (good : ∀ j, Station.Good (p j)) (j₀ : Fin m) {σ : I → ℝ} (σ0 : ∀ i, 0 < σ i)
include g q0 room good j₀ σ0

omit room in
/-- **The scales of the clocks.** Up to the time `Z` all rates are at most `Q`, the clocks do not run further than half of their period `P`, and two moments with nearly the same reading of one clock are nearly the same. -/
theorem scales {Z δ : ℝ} (Z0 : 0 ≤ Z) (δ0 : 0 < δ) : ∃ P : ℝ, 0 < P ∧ ∃ Q : ℝ, 1 ≤ Q ∧ ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ 4 * δ' ≤ P ∧
    (∀ k j ρ, p j = Station.out ρ → ∀ s ∈ Set.Icc 0 Z, swift (H k) (γ k) ρ s ≤ Q) ∧ (∀ k i, ∀ s ∈ Set.Icc 0 (Z + 1), swift (H k) (γ k) (σ i) s ≤ Q) ∧
    (∀ k j t, 0 ≤ t → 0 ≤ Station.shown (H k) (γ k) (q k) (E k) (p j) t) ∧ (∀ k j t, t ≤ Z → 2 * Station.shown (H k) (γ k) (q k) (E k) (p j) t ≤ P) ∧
    ∀ k, ∀ t ∈ Set.Icc 0 (Z + 1), ∀ t' ∈ Set.Icc 0 (Z + 1), |Station.shown (H k) (γ k) (q k) (E k) (p j₀) t' - Station.shown (H k) (γ k) (q k) (E k) (p j₀) t| ≤ 2 * δ' → |t' - t| ≤ 1 / (2 * (Z + 1)) ∧ ∀ i, |swift (H k) (γ k) (σ i) t' - swift (H k) (γ k) (σ i) t| ≤ 1 / (4 * (Z + 1)) := by
  have top : ∀ (k : S) (r : ℝ), 0 < r → ∃ Q : ℝ, ∀ s ∈ Set.Icc 0 (Z + 1), swift (H k) (γ k) r s ≤ Q := fun k r r0 => by
    obtain ⟨Q, hQ⟩ := (isCompact_Icc (a := 0) (b := Z + 1)).exists_bound_of_continuousOn (swift_continuous ((g k).smooth r0)).continuousOn
    exact ⟨Q, fun s hs => (le_abs_self _).trans (hQ s hs)⟩
  have top₁ : ∀ x : S × Fin m, ∃ Q : ℝ, ∀ ρ, p x.2 = Station.out ρ → ∀ s ∈ Set.Icc 0 (Z + 1), swift (H x.1) (γ x.1) ρ s ≤ Q := fun x => by
    have gd := good x.2
    cases h : p x.2 with
    | axis => exact ⟨0, fun ρ e => by cases e⟩
    | away => exact ⟨0, fun ρ e => by cases e⟩
    | out ρ =>
      rw [h] at gd
      obtain ⟨Q, hQ⟩ := top x.1 ρ gd
      exact ⟨Q, fun ρ' e => by cases e; exact hQ⟩
  choose Q₁ hQ₁ using top₁
  choose Q₂ hQ₂ using fun x : S × I => top x.1 (σ x.2) (σ0 x.2)
  let Q := 1 + (∑ x, |Q₁ x| + ∑ x, |Q₂ x|)
  have p₁ : 0 ≤ ∑ x, |Q₁ x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have p₂ : 0 ≤ ∑ x, |Q₂ x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have Q1 : 1 ≤ Q := le_add_of_nonneg_right (add_nonneg p₁ p₂)
  have hQ : ∀ k j ρ, p j = Station.out ρ → ∀ s ∈ Set.Icc 0 Z, swift (H k) (γ k) ρ s ≤ Q := fun k j ρ e s hs => by
    have a := hQ₁ (k, j) ρ e s ⟨hs.1, by linarith [hs.2]⟩
    have b := (le_abs_self _).trans (Finset.single_le_sum (f := fun x => |Q₁ x|) (fun x _ => abs_nonneg _) (Finset.mem_univ (k, j)))
    show _ ≤ 1 + _
    exact (a.trans b).trans (by linarith)
  have hQ' : ∀ k i, ∀ s ∈ Set.Icc 0 (Z + 1), swift (H k) (γ k) (σ i) s ≤ Q := fun k i s hs => by
    have a := hQ₂ (k, i) s hs
    have b := (le_abs_self _).trans (Finset.single_le_sum (f := fun x => |Q₂ x|) (fun x _ => abs_nonneg _) (Finset.mem_univ (k, i)))
    show _ ≤ 1 + _
    exact (a.trans b).trans (by linarith)
  let show' : S → Fin m → ℝ → ℝ := fun k j t => Station.shown (H k) (γ k) (q k) (E k) (p j) t
  have paces : ∀ k j, Continuous (Station.pace (H k) (γ k) (q k) (E k) (p j)) := fun k j => pace_flows (g k).smooth (p j) (good j)
  have up : ∀ k j, Monotone (show' k j) := fun k j => by
    refine monotone_of_deriv_nonneg (fun t => (shown_rate (g k).smooth (good j) t).differentiableAt) fun t => ?_
    rw [(shown_rate (g k).smooth (good j) t).deriv]
    exact (pace_pos (q0 k) (p j) t).le
  have s0 : ∀ k j t, 0 ≤ t → 0 ≤ show' k j t := fun k j t ht => (shown_start (p j)).symm.le.trans (up k j ht)
  -- moments that the clock cannot tell apart
  have close : ∀ᶠ δ' in 𝓝[>] (0 : ℝ), ∀ k, ∀ t ∈ Set.Icc 0 (Z + 1), ∀ t' ∈ Set.Icc 0 (Z + 1), |show' k j₀ t' - show' k j₀ t| ≤ 2 * δ' → |t' - t| ≤ 1 / (2 * (Z + 1)) ∧ ∀ i, |swift (H k) (γ k) (σ i) t' - swift (H k) (γ k) (σ i) t| ≤ 1 / (4 * (Z + 1)) := by
    refine eventually_all.mpr fun k => ?_
    have a := tells (paces k j₀) (pace_pos (q0 k) (p j₀)) (T := Z + 1) (by linarith) (by positivity : 0 < 1 / (2 * (Z + 1)))
    have b : ∀ i, ∀ᶠ δ' in 𝓝[>] (0 : ℝ), ∀ t ∈ Set.Icc 0 (Z + 1), ∀ t' ∈ Set.Icc 0 (Z + 1), |show' k j₀ t' - show' k j₀ t| ≤ 2 * δ' → |swift (H k) (γ k) (σ i) t' - swift (H k) (γ k) (σ i) t| ≤ 1 / (4 * (Z + 1)) := fun i => by
      have uc := (isCompact_Icc (a := 0) (b := Z + 1)).uniformContinuousOn_of_continuous (swift_continuous ((g k).smooth (σ0 i))).continuousOn
      obtain ⟨ω, ω0, hω⟩ := Metric.uniformContinuousOn_iff_le.mp uc (1 / (4 * (Z + 1))) (by positivity)
      filter_upwards [tells (paces k j₀) (pace_pos (q0 k) (p j₀)) (T := Z + 1) (by linarith) ω0] with δ' h t ht t' ht' n
      exact hω t' ht' t ht (h t ht t' ht' n)
    filter_upwards [a, eventually_all.mpr b] with δ' a b t ht t' ht' n using ⟨a t ht t' ht' n, fun i => b i t ht t' ht' n⟩
  obtain ⟨δ', close, δ'0, δ'δ⟩ := (close.and (Ioc_mem_nhdsGT δ0)).exists
  let P := 4 * δ' + ∑ x : S × Fin m, 2 * show' x.1 x.2 Z
  have sum0 : 0 ≤ ∑ x : S × Fin m, 2 * show' x.1 x.2 Z := Finset.sum_nonneg fun x _ => by linarith [s0 x.1 x.2 Z Z0]
  have δP : 4 * δ' ≤ P := le_add_of_nonneg_right sum0
  have sP : ∀ k j t, t ≤ Z → 2 * show' k j t ≤ P := fun k j t ht => by
    have a := Finset.single_le_sum (f := fun x : S × Fin m => 2 * show' x.1 x.2 Z) (fun x _ => by linarith [s0 x.1 x.2 Z Z0]) (Finset.mem_univ (k, j))
    have b := up k j ht
    show _ ≤ 4 * δ' + _
    linarith
  have P0 : 0 < P := by linarith
  exact ⟨P, P0, Q, Q1, δ', δ'0, δ'δ, δP, hQ, hQ', s0, sP, close⟩

/-- **A given total energy, clocks that bend space, and the time of general relativity.** The index `k` stands for a spacetime with waves of the energy `E k` and with rest masses on the axis that leave the part `q k` of the full angle. The part `left` of the angle is what is left in the end. It is given, and it is the same for all `k`. So the total energy is the same as well. The clocks rest on the axis, at distances from it, and far away. For any small errors there are clocks such that for each `k` the following holds. There is a rest mass far away, nearly the one that Einstein's equation asks for, and a state `Φ` of the whole that does not change under the law. In this state the clocks show their times in the bent spacetime for one common moment, no moment is special, and the rates at further places are those at this moment. -/
theorem borne {κ η δ τ : ℝ} (κ0 : 0 < κ) (η0 : 0 < η) (δ0 : 0 < δ) (τ0 : 0 ≤ τ) :
    ∃ P, 0 < P ∧ ∃ Q : ℝ, ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ᶠ Λ : ℕ in atTop, ∀ᶠ c in atTop, ∀ k, ∃ ν, 0 < ν ∧ |ν - (q k * Real.exp (-E k) - left)| ≤ η ∧ ∃ Φ : World (Fin m → Fin K), ‖Φ‖ = 1 ∧
      (∀ s, ‖(law hb (q k) left ν (ladder K P) p N Λ Q c).go s Φ - Φ‖ ≤ κ * |s|) ∧ ∃ moment : (Fin m → Fin K) → ℝ, (∀ d, 0 ≤ moment d) ∧
      1 - η ≤ chance {d | d ∈ Untimed.near K P (fun j => Station.shown (H k) (γ k) (q k) (E k) (p j) (moment d)) δ} Φ ∧
      (∀ t, chance {d | |moment d - t| ≤ τ} Φ ≤ η) ∧ ∀ i, ∑ d, ‖pointer hb N Λ Q (σ i) c (dial Φ d) - (swift (H k) (γ k) (σ i) (moment d) : ℂ) • dial Φ d‖ ^ 2 ≤ η := by
  classical
  let κ₁ := κ / 2
  have κ1 : 0 < κ₁ := by positivity
  let n := ⌊8 / η⌋₊ + 1
  have hn : 8 / η < n := by
    show 8 / η < ((⌊8 / η⌋₊ + 1 : ℕ) : ℝ)
    rw [Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  let T := max (long (min κ₁ (η / (16 * (4 * n * (τ + 1))))) (min η ((η / 8) ^ 2)) 1 (Fintype.card (Option (Option I ⊕ Fin n)))) 0
  let Z := T + 4 * n * (τ + 1)
  have T0 : 0 ≤ T := le_max_right _ _
  have TZ : T ≤ Z := le_add_of_nonneg_right (by positivity)
  have Z0 : 0 ≤ Z := T0.trans TZ
  obtain ⟨P, P0, Q, Q1, δ', δ'0, δ'δ, δP, hQ, hQ', s0, sP, close⟩ := scales g q0 good j₀ σ0 Z0 δ0
  let show' : S → Fin m → ℝ → ℝ := fun k j t => Station.shown (H k) (γ k) (q k) (E k) (p j) t
  refine ⟨P, P0, Q, ?_⟩
  let e := 1 / (8 * Q * (Z + 1))
  have e0 : 0 < e := by positivity
  have small : Tendsto (fun K : ℕ => m / (4 * (δ' / P) ^ 2) * (K : ℝ)⁻¹) atTop (𝓝 0) := by simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (m / (4 * (δ' / P) ^ 2))
  filter_upwards [small.eventually_le_const (by positivity : 0 < e ^ 2), eventually_gt_atTop 0] with K hK K0
  -- the energies of the clocks
  let ε : (Fin m → Fin K) → Fin m → ℝ := ladder K P
  have ε0 : ∀ l j, 0 ≤ ε l j := fun l j => div_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (Nat.cast_nonneg _)) P0.le
  let F := ∑ l, ∑ j, ε l j
  have F0 : 0 ≤ F := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ => ε0 l j
  have Fl : ∀ l, ∑ j, ε l j ≤ F := fun l => Finset.single_le_sum (f := fun l => ∑ j, ε l j) (fun l _ => Finset.sum_nonneg fun j _ => ε0 l j) (Finset.mem_univ l)
  have be0 : ∀ l, 0 ≤ beyond (ε l) p := fun l => Finset.sum_nonneg fun j _ => mul_nonneg (ε0 l j) (remote_nonneg _)
  have be1 : ∀ l, beyond (ε l) p ≤ F := fun l => le_trans (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (ε0 l j) (by cases p j <;> norm_num [Station.remote])) (Fl l)
  let a := F * Q
  have absF : ∀ l, (∑ j, |ε l j|) * Q ≤ a := fun l => mul_le_mul_of_nonneg_right (le_of_eq_of_le (Finset.sum_congr rfl fun j _ => abs_of_nonneg (ε0 l j)) (Fl l)) (by linarith)
  -- how sharp the factor of the waves has to be
  let θ : S → ℝ := fun k => min (min (η / q k) ((q k * Real.exp (-E k) - left) / (2 * q k))) (min (Real.exp (-E k) / 2) (κ₁ * q k / (2 * F * Real.exp (2 * E k) + 1)))
  have θ0 : ∀ k, 0 < θ k := fun k => by
    have := q0 k
    have := room k
    exact lt_min (lt_min (by positivity) (div_pos (by linarith) (by positivity))) (lt_min (by positivity) (by positivity))
  let G : S → ℝ := fun k => 2 * (√η + 1) / θ k
  have G0 : ∀ k, 0 < G k := fun k => div_pos (by positivity) (θ0 k)
  let x : S → ℝ := fun k => Real.exp (-E k)
  let e' : S → ℝ := fun k => min e (1 / (2 * (G k * (1 + |x k|)) * (T + 1)))
  have e'0 : ∀ k, 0 < e' k := fun k => lt_min e0 (by have := G0 k; positivity)
  let r : S → ℝ := fun k => 2 * a ^ 2 / q k ^ 2 + (F * ((q k)⁻¹ * Real.exp (E k))) ^ 2 + F * ((q k)⁻¹ * Real.exp (E k)) + (q k)⁻¹ * a
  have a0 : 0 ≤ a := mul_nonneg F0 (by linarith)
  have r0 : ∀ k, 0 ≤ r k := fun k => by have := q0 k; positivity
  have near₁ := fun k => moving_near (g k) hb (q0 k) good ε ε0 (ready K) Z0 Q1 (hQ k) (e'0 k)
  have near₂ := fun y : S × I => along hb (g y.1) (σ0 y.2) T0 (fun s hs => hQ' y.1 y.2 s ⟨hs.1, by linarith [hs.2]⟩) (by positivity : 0 < 1 / (16 * Q))
  filter_upwards [eventually_all.mpr near₁, eventually_all.mpr near₂] with N near₁ near₂
  filter_upwards [eventually_all.mpr near₁, eventually_all.mpr near₂] with Λ near₁ near₂
  have big : ∀ k, ∀ᶠ c : ℝ in atTop, 1 ≤ c ∧ 2 * a ≤ q k * c ∧ (κ₁ + r k) * (2 + 4 / θ k) ≤ c ∧ ‖fall (unit (u k) c) - (x k : ℂ) • unit (u k) c‖ ≤ 1 / (2 * G k * (T + 1)) := fun k => by
    filter_upwards [eventually_ge_atTop 1, (tendsto_id.const_mul_atTop (q0 k)).eventually_ge_atTop (2 * a), eventually_ge_atTop ((κ₁ + r k) * (2 + 4 / θ k)), (steady_unit (fall_steady (g k))).eventually_le_const (by have := G0 k; positivity : 0 < 1 / (2 * G k * (T + 1)))] with c h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  filter_upwards [eventually_all.mpr near₁, eventually_all.mpr near₂, eventually_all.mpr fun k => unit_norm (g k).there, eventually_all.mpr big] with c near₁ near₂ one big k
  obtain ⟨c1, small', large, sharp⟩ := big k
  have c0 : 0 < c := by linarith
  obtain ⟨moment, moment_in, moment_at⟩ := timed (K := K) (P := P) (a := show' k) (r := fun i => swift (H k) (γ k) (σ i)) j₀ Z0 (close k)
  let v := unit (u k) c
  let z : ℝ → ℂ := fun t => Complex.exp (Complex.I * (c * E k * t : ℝ))
  have z1 : ∀ t, ‖z t‖ = 1 := fun t => by
    show ‖Complex.exp (Complex.I * (c * E k * t : ℝ))‖ = 1
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  let w : ℝ → Space := fun t => z t • time (c * t) v
  have w1 : ∀ t, ‖w t‖ = 1 := fun t => by rw [norm_smul, z1, one_mul]; exact ((time _).norm_map _).trans (one k)
  have start : ‖beside (ready (m := m) K) v‖ = 1 := by
    have h := Untimed.moved K P (fun _ : Fin m => 0) v
    rw [show after (ladder K P) (fun _ : Fin m => 0) (ready K) = ready K from funext fun l => by simp [after]] at h
    rw [h, hands_norm K0, one k]
  have cs : ∀ i, Continuous (swift (H k) (γ k) (σ i)) := fun i => swift_continuous ((g k).smooth (σ0 i))
  let U := moving hb (q k) (q k * Real.exp (-E k)) ε p N Λ Q c
  let hand' : ℝ → World (Fin m → Fin K) := fun t => hands K (fun j => 1 / 4 + show' k j t / P) (w t)
  have track' : ∀ t ∈ Set.Icc 0 Z, ‖U.go t (beside (ready K) v) - hand' t‖ ≤ e' k := fun t ht => by
    have := near₁ k t ht
    rwa [Untimed.moved] at this
  have track : ∀ t ∈ Set.Icc 0 Z, ‖U.go t (beside (ready K) v) - hand' t‖ ≤ 1 / (8 * Q * (Z + 1)) := fun t ht => (track' t ht).trans (min_le_left _ _)
  have aim : ∀ t ∈ Set.Icc 0 Z, ‖out (Untimed.near K P (fun j => show' k j t) δ') (hand' t)‖ ≤ 1 / (8 * Q * (Z + 1)) := fun t ht => by
    have h := hands_show K0 δ'0 δP (fun j => s0 k j t ht.1) (fun j => sP k j t ht.2) (w t) subset_rfl
    rw [w1 t, one_pow, mul_one] at h
    exact (sq_le_sq₀ (norm_nonneg _) e0.le).mp (h.trans (le_trans (le_of_eq (by rw [← div_div, div_eq_mul_inv _ (K : ℝ)])) hK))
  have hR : ∀ i, ‖pointer hb N Λ Q (σ i) c‖ ≤ Q := fun i => cap_le (zero_le_one.trans Q1) _
  have hf : ∀ i d, 0 ≤ swift (H k) (γ k) (σ i) (moment d) ∧ swift (H k) (γ k) (σ i) (moment d) ≤ Q := fun i d => ⟨(Real.exp_pos _).le, hQ' k i _ (moment_in d)⟩
  have gapQ : ∀ i Ψ, ‖gap (pointer hb N Λ Q (σ i) c) (fun d => swift (H k) (γ k) (σ i) (moment d)) Ψ‖ ≤ 2 * Q * ‖Ψ‖ := fun i => gap_le K0 (hR i) fun d => by rw [abs_of_nonneg (hf i d).1]; exact (hf i d).2
  let B : Option I → World (Fin m → Fin K) →L[ℂ] World (Fin m → Fin K) := fun o => o.elim (strict (G k) (x k)) fun i => (gap (pointer hb N Λ Q (σ i) c) fun d => swift (H k) (γ k) (σ i) (moment d)).mkContinuous (2 * Q) (gapQ i)
  have sharpen : ∀ t ∈ Set.Icc 0 T, ‖strict (G k) (x k) (U.go t (beside (ready K) v))‖ ≤ 1 / (T + 1) := fun t ht => by
    rw [← sub_add_cancel (U.go t (beside (ready K) v)) (hand' t), map_add]
    have a1 := (strict_le (G k) (x k) (U.go t (beside (ready K) v) - hand' t)).trans (mul_le_mul_of_nonneg_left ((track' t ⟨ht.1, ht.2.trans TZ⟩).trans (min_le_right _ _)) (by positivity))
    have a2 : ‖strict (G k) (x k) (hand' t)‖ ≤ |G k| * (1 / (2 * G k * (T + 1))) := by
      rw [strict_hands K0, fall_time _ _ _ (z1 t)]
      exact mul_le_mul_of_nonneg_left sharp (abs_nonneg _)
    refine (norm_add_le _ _).trans ((add_le_add a1 a2).trans_eq ?_)
    have g0 := G0 k
    have x0 : 0 < 1 + |x k| := by positivity
    rw [abs_of_pos g0]
    field_simp
    ring
  have hB : ∀ o, ∫ t in (0 : ℝ)..T, ‖B o (U.go t (beside (ready K) v))‖ ^ 2 ≤ 1 := fun o => by
    cases o with
    | none =>
      refine flat U _ _ T0 (C := 1 / (T + 1)) ?_ sharpen
      rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
      nlinarith
    | some i => exact asked hb K0 U N Λ (σ i) c v z1 w1 T0 TZ Q1 track aim (hf i) (cs i) (fun t ht => ⟨(Real.exp_pos _).le, hQ' k i t ⟨ht.1, (ht.2.trans TZ).trans (le_add_of_nonneg_right zero_le_one)⟩⟩) (fun t ht d hd => (moment_at t ⟨ht.1, ht.2.trans TZ⟩ d hd).2.2 i) (near₂ (k, i)) _ fun _ => rfl
  obtain ⟨Φ, Φ1, st, o, im, ga⟩ := kept_by K0 U start w1 κ1 η0 τ0 hn (le_max_left _ _ : _ ≤ T) T0 (le_refl Z) Q1 track aim (fun t ht d hd => (moment_at t ht d hd).2.1)
    (D := {d | d ∈ Untimed.near K P (fun j => show' k j (moment d)) δ}) (fun t ht d hd j => ((moment_at t ⟨ht.1, ht.2.trans TZ⟩ d hd).1 j).trans δ'δ) B hB
  have sq : ‖many (fun _ => fall) Φ - (x k : ℂ) • Φ‖ ≤ θ k / 2 := by
    have a1 : ‖strict (G k) (x k) Φ‖ ^ 2 ≤ η := ga none
    have a2 : ‖strict (G k) (x k) Φ‖ ≤ √η := Real.le_sqrt_of_sq_le a1
    have a3 : ‖strict (G k) (x k) Φ‖ = G k * ‖many (fun _ => fall) Φ - (x k : ℂ) • Φ‖ := by
      show ‖(G k : ℂ) • (many (fun _ => fall) Φ - (x k : ℂ) • Φ)‖ = _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (G0 k).le]
    rw [a3] at a2
    have t0 := θ0 k
    have a4 : G k * (θ k / 2) = √η + 1 := by simp only [G]; field_simp
    exact le_of_mul_le_mul_left (a2.trans (by rw [a4]; linarith)) (G0 k)
  obtain ⟨ν, ν0, νη, fixed⟩ := balanced hb (q0 k) (room k) κ1 c1 Q1 F0 a0 ε0 be1 absF small' (θ0 k) ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)) large N Λ Φ1 st sq
  refine ⟨ν, ν0, νη, Φ, Φ1, fun s => (fixed s).trans_eq (by simp only [κ₁]; ring), moment, fun d => (moment_in d).1, ?_, im, fun i => ?_⟩
  · have Φ0 : Φ ≠ 0 := fun h => by rw [h, norm_zero] at Φ1; exact zero_ne_one Φ1
    rw [chance_rest K0 _ Φ0, Φ1, one_pow, div_one]
    linarith
  · have o' : ‖gap (pointer hb N Λ Q (σ i) c) (fun d => swift (H k) (γ k) (σ i) (moment d)) Φ‖ ^ 2 ≤ η := ga (some i)
    rwa [gap_sq] at o'
end result

#print axioms join_number
#print axioms join_back
#print axioms kept_by
#print axioms many_le
#print axioms value
#print axioms retuned
#print axioms tells
#print axioms strict_hands
#print axioms strict_le
#print axioms held_bound
#print axioms balanced
#print axioms asked
#print axioms fall_time
#print axioms timed
#print axioms scales
#print axioms borne
end Borne
