import Rated
import Brinks

/- **One spacetime with both polarizations out of one family of states.** A family of states shows an energy, the lengths at each event and the rate of clocks, if the operators for them act on it like numbers at large scales. This file proves that a family of states can show only one spacetime. The states with both polarizations do show one, and it solves Einstein's equations for empty space in four dimensions. -/
namespace Regained
open Swaps Mirror Weave Entries Glide Evolve Faithful Large Firm Offaxis Determinants Turns Twisted Whirl Priced Tempo Least Curvature Crosswise Entire Rated
open Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

/-- **The vectors `A c` are at large scales the number `z` times the state `u c`**, up to a rest that is small compared with the state. -/
def Acts (u : ℝ → Waves) (A : ℝ → Space) (z : ℂ) : Prop := (fun c => A c - z • into (u c)) =o[atTop] u

/-- The number is fixed by the states. -/
theorem acts_one {u : ℝ → Waves} (ne : ∀ᶠ c in atTop, u c ≠ 0) {A : ℝ → Space} {z z' : ℂ} (h : Acts u A z) (h' : Acts u A z') : z = z' := by
  by_contra n
  have o : (fun c => (z' - z) • into (u c)) =o[atTop] u := (h.sub h').congr_left fun c => by rw [sub_smul]; abel
  have o' : (fun c => (z' - z) • u c) =o[atTop] u := IsLittleO.of_norm_left (o.norm_left.congr_left fun c => by rw [norm_smul, norm_smul, LinearIsometry.norm_map])
  have s := (isLittleO_const_smul_left (sub_ne_zero.mpr (Ne.symm n))).mp o'
  obtain ⟨c, hc, hc'⟩ := ((isLittleO_iff.mp s (c := 1 / 2) (by norm_num)).and ne).exists
  have := norm_pos_iff.mpr hc'
  linarith

/-- The length of a vector on the axis directions, from the height `H` and the slope `χ`. -/
noncomputable def ruler (H χ : ℝ) (v : Bool → ℂ) : ℝ := Real.exp H * ‖v false + χ * v true‖ ^ 2 + Real.exp (-H) * ‖v true‖ ^ 2

/-- **What a family of states shows.** The states belong to larger and larger scales `c`. The number `b` is the damping next to each operator of the metric.

* A damping by `k` acts like `e^{-kE}`.
* Take a vector and all trials that have it in the middle. Each trial gives an operator for a length around the event. The least number that these operators have on the states is the length of the vector.
* The determinants with `2N` rows act like numbers, in every order of the operators, and the numbers go to `e^{2γ}`. -/
structure Shows {b : ℝ} (hb : 1 / 2 < b) (u : ℝ → Waves) (E : ℝ) (H χ γ : ℝ → ℝ → ℝ) : Prop where
  energy : ∀ (k : ℝ) (hk : 0 ≤ k), Acts u (fun c => into (slide (ahead k hk) (u c))) (Real.exp (-(k * E)) : ℂ)
  lengths : ∀ t r, 0 < r → ∀ v : Bool → ℂ, IsLeast {s : ℝ | ∃ p, Trial p v ∧ Acts u (fun c => Offaxis.lengths hb c (fun _ : Fin 1 => p) (fun _ => (r, t)) [0] (u c)) (s * (Real.exp (-(2 * b * E)) : ℂ))} (ruler (H t r) (χ t r) v)
  clocks : ∀ t r, 0 < r → ∃ d : ℕ → ℂ, Tendsto d atTop (𝓝 (Real.exp (2 * γ t r) : ℂ)) ∧ ∀ N, ∀ ord : List (Fin (N + N)), ord.Nodup → (∀ i, i ∈ ord) →
    Acts u (fun c => determinant hb c (mode N) (r, t) ord (u c)) (d N * (Real.exp (-(2 * b * (N + N : ℕ) * E)) : ℂ))

theorem ruler_one {H χ H' χ' : ℝ} (h : ∀ v, ruler H χ v = ruler H' χ' v) : H = H' ∧ χ = χ' := by
  have h1 := h fun a => if a then 0 else 1
  have h2 := h fun a => if a then 1 else 0
  have h3 := h fun _ => 1
  have n : ∀ x : ℝ, ‖(1 : ℂ) + x‖ ^ 2 = (1 + x) ^ 2 := fun x => by rw [show (1 : ℂ) + x = ((1 + x : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [ruler, if_true, if_false, Bool.false_eq_true, mul_one, mul_zero, add_zero, zero_add, norm_one, norm_zero, one_pow, zero_pow two_ne_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs, n] at h1 h2 h3
  have e : H = H' := Real.exp_injective h1
  subst e
  refine ⟨rfl, ?_⟩
  have := Real.exp_pos H
  have : Real.exp H * (χ - χ') = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (Real.exp_pos H).ne')

/-- **A family of states shows at most one energy and one geometry.** -/
theorem shows_one {b : ℝ} {hb : 1 / 2 < b} {u : ℝ → Waves} (ne : ∀ᶠ c in atTop, u c ≠ 0) {E E' : ℝ} {H χ γ H' χ' γ' : ℝ → ℝ → ℝ} (h : Shows hb u E H χ γ) (h' : Shows hb u E' H' χ' γ') :
    E = E' ∧ ∀ t r, 0 < r → H t r = H' t r ∧ χ t r = χ' t r ∧ γ t r = γ' t r := by
  have e : E = E' := by
    have := acts_one ne (h.energy 1 zero_le_one) (h'.energy 1 zero_le_one)
    have := Real.exp_injective (Complex.ofReal_injective this)
    linarith
  subst e
  refine ⟨rfl, fun t r r0 => ?_⟩
  obtain ⟨a, c⟩ := ruler_one fun v => (h.lengths t r r0 v).unique (h'.lengths t r r0 v)
  refine ⟨a, c, ?_⟩
  obtain ⟨d, l, s⟩ := h.clocks t r r0
  obtain ⟨d', l', s'⟩ := h'.clocks t r r0
  have q : d = d' := funext fun N => by
    have := acts_one ne (s N (List.finRange (N + N)) (List.nodup_finRange _) fun i => List.mem_finRange i) (s' N (List.finRange (N + N)) (List.nodup_finRange _) fun i => List.mem_finRange i)
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') this
  subst q
  have := Real.exp_injective (Complex.ofReal_injective (tendsto_nhds_unique l l'))
  linarith

/-- Two functions with the same two derivatives differ by a fixed number. -/
theorem same_slopes {A A' P Q : ℝ → ℝ → ℝ} (h : Two A P Q) (h' : Two A' P Q) : ∃ k, ∀ t r, 0 < r → A' t r = A t r + k := by
  have time : ∀ t s r, 0 < r → A' t r - A t r = A' s r - A s r := fun t s r hr => by
    have d : ∀ x, HasDerivAt (fun x => A' x r - A x r) 0 x := fun x => by simpa using (h' x r hr).1.sub (h x r hr).1
    exact is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) (fun x => (d x).deriv) t s
  have far : ∀ t r s, 0 < r → 0 < s → A' t r - A t r = A' t s - A t s := fun t r s hr hs => by
    have d : ∀ x, HasDerivAt (fun x => A' t (Real.exp x) - A t (Real.exp x)) 0 x := fun x => by
      have a := (h' t _ (Real.exp_pos x)).2.comp x (Real.hasDerivAt_exp x)
      have b := (h t _ (Real.exp_pos x)).2.comp x (Real.hasDerivAt_exp x)
      simpa using a.sub b
    have := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) (fun x => (d x).deriv) (Real.log r) (Real.log s)
    simpa only [Real.exp_log hr, Real.exp_log hs] using this
  refine ⟨A' 0 1 - A 0 1, fun t r hr => ?_⟩
  have := (time t 0 r hr).trans (far 0 r 1 hr one_pos)
  linarith

section state
variable {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 < ν)

/-- The states with both polarizations. -/
noncomputable def states (α ν c : ℝ) : Waves := turned α ν c 0

include α0 ν0

theorem states_ne : ∀ᶠ c in atTop, states α ν c ≠ 0 := by
  filter_upwards [(turned_solid α0 ν0).there] with c hc using norm_pos_iff.mp hc

omit α0 ν0 in
/-- An average of the metric on the axis is a real number. -/
theorem average_real (p : ℂ → Bool → ℂ) (ρ τ : ℝ) : ((average (axial α ν) p ρ τ).re : ℂ) = average (axial α ν) p ρ τ := by
  have f : ∀ s v, form (fun a b => axial α ν a b s) v = ((form (fun a b => axial α ν a b s) v).re : ℂ) := fun s v => by
    refine (Complex.conj_eq_iff_re.mp ?_).symm
    have y : axial α ν true false s = axial α ν false true s := rfl
    simp only [form, Fintype.sum_bool, y, map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  have : average (axial α ν) p ρ τ = ((∫ θ, (form (fun a b => axial α ν a b (τ + ρ * Real.cos θ)) (p (rim θ))).re ∂around : ℝ) : ℂ) := by
    rw [average]
    exact (MeasureTheory.integral_congr_ae (Eventually.of_forall fun θ => f _ _)).trans integral_ofReal
  rw [this, Complex.ofReal_re]

/-- The length in the metric `event` is what the height and the slope give. -/
theorem ruler_long {t r : ℝ} (hr : 0 < r) (v : Bool → ℂ) : ruler (height α ν t r) (slope α ν t r) v = long α ν r t v := by
  obtain ⟨p, -⟩ := event_pos α0 ν0 hr t
  have d := event_det α0 ν0 hr t
  rw [show event α ν true false r t = event α ν false true r t from rfl] at d
  have n : ‖v false + slope α ν t r * v true‖ ^ 2 = ‖v false‖ ^ 2 + 2 * slope α ν t r * (conj (v false) * v true).re + slope α ν t r ^ 2 * ‖v true‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [ruler, n, Real.exp_neg, height, long, show entry α ν false false t r = event α ν false false r t from rfl, Real.exp_log p, Entire.slope, show entry α ν false false t r = event α ν false false r t from rfl, show entry α ν false true t r = event α ν false true r t from rfl]
  field_simp
  linear_combination (-(‖v true‖ ^ 2)) * d

/-- **The states with both polarizations show a spacetime.** -/
theorem shows {b : ℝ} (hb : 1 / 2 < b) : Shows hb (states α ν) (worth α ν) (height α ν) (slope α ν) fun t r => tempo α ν r t where
  energy k hk := by
    have e := turned_energy α0 ν0 0 hk
    have o : (fun c => slide (ahead k hk) (states α ν c) - (Real.exp (-(k * worth α ν)) : ℂ) • states α ν c) =o[atTop] states α ν := by
      refine (IsLittleO.of_norm_right (g' := states α ν) e).congr' ?_ EventuallyEq.rfl
      filter_upwards [turned_slid α0 ν0.le 0 hk] with c hc
      rw [states, hc]
    refine IsLittleO.of_norm_left (o.norm_left.congr_left fun c => ?_)
    rw [← map_smul, ← map_sub, LinearIsometry.norm_map]
  lengths t r hr v := by
    have number : ∀ p, Trial p v → Acts (states α ν) (fun c => Offaxis.lengths hb c (fun _ : Fin 1 => p) (fun _ => (r, t)) [0] (states α ν c)) (average (axial α ν) p r t * (Real.exp (-(2 * b * worth α ν)) : ℂ)) := fun p hp => by
      have w := twisted_events α0 ν0 hb (fun _ : Fin 1 => (r, t)) (fun _ => hr.ne') (p := fun _ => p) (fun _ a => hp.good a) (ord := [0]) (by simp) (fun i => by simp [Subsingleton.elim i 0]) 0
      simp only [Finset.univ_unique, Finset.prod_const, Finset.card_singleton, pow_one, List.length_singleton, Nat.cast_one, mul_one] at w
      have d := Rated.into_damp (turned_energy α0 ν0 0 (k := 2 * b) (by linarith)) (average (axial α ν) p r t)
      exact (IsLittleO.of_norm_right (g' := states α ν) (w.add d)).congr_left fun c => by simp only [states]; abel
    rw [ruler_long α0 ν0 hr]
    obtain ⟨⟨p, hp, e⟩, low⟩ := event_least α0 ν0 hr t v
    refine ⟨⟨p, hp, ?_⟩, ?_⟩
    · rw [e, average_real]
      exact number p hp
    · rintro s ⟨q, hq, a⟩
      have := acts_one (states_ne α0 ν0) a (number q hq)
      have := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') this
      exact low ⟨q, hq, by rw [← this, Complex.ofReal_re]⟩
  clocks t r hr := by
    obtain ⟨d, l, s⟩ := Rated.clock_rate α0 ν0 hb hr t
    exact ⟨d, l, fun N ord nd full => IsLittleO.of_norm_right (g' := states α ν) (s N ord nd full 0)⟩

/-- **One spacetime with both polarizations.** The states show exactly one energy `E` and one set of functions `H`, `χ` and `γ` at all events away from the axis. There is a function `A` with the derivatives that `H` and `χ` give, and it is fixed up to a constant number. The metric `e^H (e^γ (-dτ² + dρ²) + ρ² dφ²) + e^{-H} (dz + A dφ)²` made of them solves Einstein's equations for empty space. On the axis `γ` is zero, and far away it is twice the energy. -/
theorem one_spacetime {b : ℝ} (hb : 1 / 2 < b) : ∃ (E : ℝ) (H χ γ : ℝ → ℝ → ℝ), Shows hb (states α ν) E H χ γ
    ∧ (∀ E' H' χ' γ', Shows hb (states α ν) E' H' χ' γ' → E' = E ∧ ∀ t r, 0 < r → H' t r = H t r ∧ χ' t r = χ t r ∧ γ' t r = γ t r)
    ∧ (∃ A, Two A (shiftT H χ) (shiftR H χ) ∧ ∀ A', Two A' (shiftT H χ) (shiftR H χ) → ∃ k, ∀ t r, 0 < r → A' t r = A t r + k)
    ∧ (∀ A, Two A (shiftT H χ) (shiftR H χ) → ∀ j k x, 0 < x 1 → ricci (parts H χ A γ).metric j k x = 0)
    ∧ ∀ t, Tendsto (γ t) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (γ t) atTop (𝓝 (2 * E)) := by
  refine ⟨_, _, _, _, shows α0 ν0 hb, fun E' H' χ' γ' h => ?_, ⟨twist α ν, (first α0 ν0).shift, fun A' h => same_slopes (first α0 ν0).shift h⟩, fun A h j k x hx => ?_, fun t => ⟨Brinks.tempo_axis α0 ν0 t, Brinks.tempo_far α0 ν0 t⟩⟩
  · exact shows_one (states_ne α0 ν0) h (shows α0 ν0 hb)
  · exact ({ first α0 ν0 with shift := h } : First (height α ν) (slope α ν) A (other α ν) fun t r => tempo α ν r t).empty j k x hx
end state

#print axioms acts_one
#print axioms ruler_one
#print axioms shows_one
#print axioms same_slopes
#print axioms states_ne
#print axioms average_real
#print axioms ruler_long
#print axioms shows
#print axioms one_spacetime
end Regained
