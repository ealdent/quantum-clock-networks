import Glide
import Faraway
import Halfplane
import Rates

/- The energy of the theory. Every state made by finitely many letters changes at a rate in time, and its energy is not negative. In the long run every state that has nothing in common with the vacuum becomes as different as possible from every given state. -/
namespace Evolve
open Swaps Mirror Weave Entries Relations Conjugate Shift Halfplane Glide
open Filter Topology
open scoped ComplexConjugate InnerProductSpace

/-- A real amount to the right. -/
def ahead (r : ℝ) (h : 0 ≤ r) : Ahead := ⟨r, by simpa using h⟩

theorem shrunk_word (w : Word Place) : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ∀ h : 0 ≤ ε, ε ≤ δ → ∃ w', carried (ahead ε h) w' = w := by
  induction w with
  | nil => exact ⟨1, one_pos, fun _ _ _ => ⟨[], rfl⟩⟩
  | cons p r ih =>
    obtain ⟨⟨z, a⟩, b⟩ := p
    obtain ⟨δ, dp, hd⟩ := ih
    have hz := z.2
    refine ⟨min δ ((z.1.re - 1 / 2) / 2), lt_min dp (by linarith), fun ε h he => ?_⟩
    obtain ⟨w', hw⟩ := hd ε h (he.trans (min_le_left _ _))
    have le := he.trans (min_le_right _ _)
    refine ⟨((⟨z.1 - ε, by rw [Complex.sub_re, Complex.ofReal_re]; linarith⟩, a), b) :: w', ?_⟩
    rw [← hw]
    exact congrArg (· :: _) (Prod.ext (Prod.ext (Subtype.ext (sub_add_cancel _ _)) rfl) rfl)

/-- Every state is some state moved a little to the right. -/
theorem shrunk (q : State) : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ∀ h : 0 ≤ ε, ε ≤ δ → ∃ q', move (ahead ε h) q' = q := by
  obtain ⟨s, rfl⟩ := state_surjective q
  induction s using every with
  | zero => exact ⟨1, one_pos, fun _ _ _ => ⟨0, by simp⟩⟩
  | add x y hx hy =>
    obtain ⟨δ, dp, hd⟩ := hx
    obtain ⟨δ', dp', hd'⟩ := hy
    refine ⟨min δ δ', lt_min dp dp', fun ε h he => ?_⟩
    obtain ⟨q, hq⟩ := hd ε h (he.trans (min_le_left _ _))
    obtain ⟨q', hq'⟩ := hd' ε h (he.trans (min_le_right _ _))
    exact ⟨q + q', by rw [map_add, map_add, hq, hq']⟩
  | mul a x hx =>
    obtain ⟨δ, dp, hd⟩ := hx
    refine ⟨δ, dp, fun ε h he => ?_⟩
    obtain ⟨q, hq⟩ := hd ε h he
    exact ⟨a • q, by rw [map_smul, map_smul, hq]⟩
  | one w =>
    obtain ⟨δ, dp, hd⟩ := shrunk_word w
    refine ⟨δ, dp, fun ε h he => ?_⟩
    obtain ⟨w', hw⟩ := hd ε h he
    exact ⟨state (word w'), by rw [move_state, shift_word, hw]⟩

/-- **The overlap of a state with a moved state is a smooth function**, in all directions of the half-plane and a little beyond. -/
theorem smooth (q r : State) : ∃ δ : ℝ, 0 < δ ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F right ∧ ∀ k : Ahead, product q (move k r) = F (δ + k.1) := by
  obtain ⟨δ, dp, hd⟩ := shrunk r
  obtain ⟨r', hr⟩ := hd δ dp.le le_rfl
  refine ⟨δ, dp, fun k => product q (go k r'), product_smooth q r', fun k => ?_⟩
  have h : 0 ≤ ((δ : ℂ) + k.1).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    linarith [k.2]
  show product q (move k r) = product q (go (δ + k.1) r')
  rw [go_eq h, ← hr, move_add]
  rfl

theorem right_real {δ : ℝ} (dp : 0 < δ) (t : ℝ) : (δ : ℂ) + t * Complex.I ∈ right := by
  show 0 < ((δ : ℂ) + t * Complex.I).re
  simpa using dp

/-- **Every state made by finitely many letters changes at a rate in time.** -/
theorem rate (q : Waves) : ∃ v, HasDerivAt (fun t => time t (into q)) v 0 := by
  obtain ⟨δ, dp, F, dF, hF⟩ := smooth (back q) q
  have d1 : ∀ k ∈ right, HasDerivAt F (deriv F k) k := fun k hk => ((dF k hk).differentiableAt (right_open.mem_nhds hk)).hasDerivAt
  have dF' : DifferentiableOn ℂ (deriv F) right := dF.deriv right_open
  have d2 : ∀ k ∈ right, HasDerivAt (deriv F) (deriv (deriv F) k) k := fun k hk => ((dF' k hk).differentiableAt (right_open.mem_nhds hk)).hasDerivAt
  have dF'' : DifferentiableOn ℂ (deriv (deriv F)) right := dF'.deriv right_open
  have line : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (δ : ℂ) + t * Complex.I) Complex.I t := fun t => by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add (δ : ℂ)
  refine Rates.rate (K := fun t => F (δ + t * Complex.I)) (K' := fun t => deriv F (δ + t * Complex.I) * Complex.I) (K'' := fun t => deriv (deriv F) (δ + t * Complex.I) * Complex.I * Complex.I) (fun s t => ?_) (fun t => ?_) (fun t => ?_) ?_
  · have e : time t (into q) = time s (time (t - s) (into q)) := by rw [← time_add, add_sub_cancel]
    rw [e, (time s).inner_map_map, time_into, into.inner_map_map]
    exact hF (later (t - s))
  · exact (d1 _ (right_real dp t)).comp t (line t)
  · exact ((d2 _ (right_real dp t)).comp t (line t)).mul_const _
  · have : ContinuousAt (deriv (deriv F)) ((δ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := ((dF'' _ (right_real dp 0)).differentiableAt (right_open.mem_nhds (right_real dp 0))).continuousAt
    exact ((this.comp (f := fun t : ℝ => (δ : ℂ) + t * Complex.I) (line 0).continuousAt).mul_const _).mul_const _

/-- **The energy operator.** It is defined on the states made by finitely many letters. -/
noncomputable def energy : Waves →ₗ[ℂ] Space where
  toFun q := Complex.I • deriv (fun t => time t (into q)) 0
  map_add' q r := by
    have := ((rate q).choose_spec.differentiableAt.hasDerivAt.add (rate r).choose_spec.differentiableAt.hasDerivAt).deriv
    rw [← smul_add, ← this]
    congr 2
    funext t
    simp only [Pi.add_apply, map_add]
  map_smul' k q := by
    have := ((rate q).choose_spec.differentiableAt.hasDerivAt.const_smul k).deriv
    rw [RingHom.id_apply, smul_comm k, ← this]
    congr 2
    funext t
    simp only [Pi.smul_apply, map_smul]

/-- **The equation of motion.** -/
theorem moves (q : Waves) : HasDerivAt (fun t => time t (into q)) (-Complex.I • energy q) 0 := by
  have : -Complex.I • energy q = deriv (fun t => time t (into q)) 0 := by
    change -Complex.I • Complex.I • deriv (fun t => time t (into q)) 0 = _
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [this]
  exact (rate q).choose_spec.differentiableAt.hasDerivAt

/-- **Far away in time, or in the half-plane, only the vacuum part is left.** -/
theorem far {α : Type*} {l : Filter α} {k : α → Ahead} (hk : Tendsto (fun i => ‖(k i).1‖) l atTop) (q r : Waves) : Tendsto (fun i => ⟪q, slide (k i) r⟫_ℂ) l (𝓝 (⟪q, empty⟫_ℂ * ⟪empty, r⟫_ℂ)) := by
  have := Faraway.product_far hk (back q) r
  have e : product (vac : State) r = ⟪empty, r⟫_ℂ := by rw [← back_vac]; rfl
  rw [e] at this
  exact this

theorem slide_inner (k : Ahead) (q r : Waves) : ⟪slide k q, r⟫_ℂ = ⟪q, slide k.bar r⟫_ℂ := by
  have h : ∀ q r : State, product (back (move k q)) r = product (back q) (move k.bar r) := fun q r => by rw [back_move, product_move]
  exact h q r

/-- **To move to the right does not make a state longer.** -/
theorem shorter {r : ℝ} (h : 0 ≤ r) (q : Waves) : ‖slide (ahead r h) q‖ ≤ ‖q‖ := by
  rcases h.eq_or_lt with rfl | rp
  · have : slide (ahead 0 h) q = q := move_zero q
    rw [this]
  by_contra longer
  push_neg at longer
  have q0 : 0 < ‖q‖ := norm_pos_iff.mpr fun e => by rw [e, map_zero] at longer; exact lt_irrefl _ longer
  have h2 : ∀ n : ℕ, 0 ≤ 2 ^ n * r := fun n => by positivity
  -- doubling
  have twice : ∀ n : ℕ, ‖slide (ahead _ (h2 n)) q‖ ^ 2 ≤ ‖q‖ * ‖slide (ahead _ (h2 (n + 1))) q‖ := fun n => by
    have e : ⟪slide (ahead _ (h2 n)) q, slide (ahead _ (h2 n)) q⟫_ℂ = ⟪q, slide (ahead _ (h2 (n + 1))) q⟫_ℂ := by
      rw [slide_inner]
      congr 1
      change move _ (move _ q) = move _ q
      rw [move_add]
      congr 2
      refine Subtype.ext ?_
      simp only [ahead, Ahead.bar, Complex.conj_ofReal]
      push_cast
      ring
    have a := norm_inner_le_norm (𝕜 := ℂ) q (slide (ahead _ (h2 (n + 1))) q)
    rw [← e, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at a
    exact a
  set c := ‖slide (ahead _ h) q‖ / ‖q‖ with hc
  have c1 : 1 < c := (one_lt_div q0).mpr longer
  have grows : ∀ n : ℕ, c ^ (n + 1) * ‖q‖ ≤ ‖slide (ahead _ (h2 n)) q‖ := fun n => by
    induction n with
    | zero =>
      have : ahead _ (h2 0) = ahead r h := Subtype.ext (by simp [ahead])
      rw [this, zero_add, pow_one, hc, div_mul_cancel₀ _ q0.ne']
    | succ n ih =>
      have t := twice n
      have one : c * ‖q‖ ≤ c ^ (n + 1) * ‖q‖ := mul_le_mul_of_nonneg_right (le_self_pow₀ c1.le (Nat.succ_ne_zero n)) q0.le
      have low : c ^ (n + 1) * ‖q‖ * (c * ‖q‖) ≤ ‖slide (ahead _ (h2 n)) q‖ ^ 2 := by
        rw [sq]
        exact mul_le_mul ih (one.trans ih) (by positivity) (norm_nonneg _)
      have : ‖q‖ * (c ^ (n + 1 + 1) * ‖q‖) ≤ ‖q‖ * ‖slide (ahead _ (h2 (n + 1))) q‖ := by
        refine le_trans (le_of_eq ?_) (low.trans t)
        ring
      exact le_of_mul_le_mul_left this q0
  -- but the lengths have a limit
  have hk : Tendsto (fun n : ℕ => ‖(ahead _ (h2 (n + 1))).1‖) atTop atTop := by
    have : ∀ n : ℕ, ‖(ahead _ (h2 (n + 1))).1‖ = 2 ^ (n + 1) * r := fun n => by
      change ‖((2 ^ (n + 1) * r : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_of_nonneg (h2 _)]
    simp only [this]
    exact ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)).atTop_mul_const rp
  have lim := (far hk q q).norm
  have up : Tendsto (fun n : ℕ => (c ^ (n + 1) * ‖q‖) ^ 2) atTop atTop := by
    have := ((tendsto_pow_atTop_atTop_of_one_lt c1).comp (tendsto_add_atTop_nat 1)).atTop_mul_const q0
    exact (tendsto_pow_atTop two_ne_zero).comp this
  refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono (fun n => ?_) up) _ lim
  have e : ⟪slide (ahead _ (h2 n)) q, slide (ahead _ (h2 n)) q⟫_ℂ = ⟪q, slide (ahead _ (h2 (n + 1))) q⟫_ℂ := by
    rw [slide_inner]
    congr 1
    change move _ (move _ q) = move _ q
    rw [move_add]
    congr 2
    refine Subtype.ext ?_
    simp only [ahead, Ahead.bar, Complex.conj_ofReal]
    push_cast
    ring
  rw [← e, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  exact pow_le_pow_left₀ (by positivity) (grows n) 2

/-- **The energy is not negative.** -/
theorem energy_pos (q : Waves) : 0 ≤ (⟪into q, energy q⟫_ℂ).re := by
  obtain ⟨δ, dp, F, dF, hF⟩ := smooth (back q) q
  have hd : (δ : ℂ) ∈ right := by show 0 < (δ : ℂ).re; simpa using dp
  have d : HasDerivAt F (deriv F δ) δ := ((dF _ hd).differentiableAt (right_open.mem_nhds hd)).hasDerivAt
  -- in time
  have a : HasDerivAt (fun t : ℝ => ⟪into q, time t (into q)⟫_ℂ) ⟪into q, -Complex.I • energy q⟫_ℂ 0 := by
    have := (hasDerivAt_const (0 : ℝ) (into q)).inner ℂ (moves q)
    simpa using this
  have b : HasDerivAt (fun t : ℝ => ⟪into q, time t (into q)⟫_ℂ) (deriv F δ * Complex.I) 0 := by
    have line : HasDerivAt (fun t : ℝ => (δ : ℂ) + t * Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add (δ : ℂ)
    have d' : HasDerivAt F (deriv F δ) ((δ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by simpa using d
    refine (d'.comp (0 : ℝ) line).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change ⟪into q, time t (into q)⟫_ℂ = F (δ + t * Complex.I)
    rw [time_into, into.inner_map_map]
    exact hF (later t)
  have e : ⟪into q, energy q⟫_ℂ = -deriv F δ := by
    have := a.unique b
    rw [inner_smul_right] at this
    linear_combination Complex.I * this + (⟪into q, energy q⟫_ℂ + deriv F δ) * Complex.I_mul_I
  rw [e, Complex.neg_re, neg_nonneg]
  -- to the right
  have c : HasDerivAt (fun r : ℝ => (F (δ + r)).re) (deriv F δ).re 0 := by
    have line : HasDerivAt (fun r : ℝ => (δ : ℂ) + r) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add (δ : ℂ)
    have d' : HasDerivAt F (deriv F δ) ((δ : ℂ) + ((0 : ℝ) : ℂ)) := by simpa using d
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (d'.comp (0 : ℝ) line)
    simpa using this
  have down : ∀ r : ℝ, 0 ≤ r → (F (δ + r)).re ≤ (F (δ + (0 : ℝ))).re := fun r hr => by
    have v : ∀ (r : ℝ) (hr : 0 ≤ r), F (δ + r) = ⟪q, slide (ahead r hr) q⟫_ℂ := fun r hr => (hF (ahead r hr)).symm
    have z : slide (ahead 0 le_rfl) q = q := move_zero q
    rw [v r hr, v 0 le_rfl, z]
    have n : (⟪q, q⟫_ℂ).re = ‖q‖ * ‖q‖ := by
      have := inner_self_eq_norm_mul_norm (𝕜 := ℂ) q
      exact this
    rw [n]
    exact ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans (mul_le_mul_of_nonneg_left (shorter hr q) (norm_nonneg _))
  by_contra pos
  push_neg at pos
  have := (hasDerivAt_iff_tendsto_slope_zero.mp c).mono_left (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
  have ev := this.eventually (lt_mem_nhds pos)
  obtain ⟨r, hr, hr'⟩ := (ev.and self_mem_nhdsWithin).exists
  have hr' : 0 < r := hr'
  simp only [zero_add, smul_eq_mul] at hr
  have := down r hr'.le
  have : r⁻¹ * ((F (δ + r)).re - (F (δ + (0 : ℝ))).re) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr'.le) (by linarith)
  linarith

#print axioms shrunk_word
#print axioms shrunk
#print axioms smooth
#print axioms right_real
#print axioms rate
#print axioms moves
#print axioms far
#print axioms slide_inner
#print axioms shorter
#print axioms energy_pos
end Evolve
