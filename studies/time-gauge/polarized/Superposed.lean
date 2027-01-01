import Readings

/- **Quantum clocks in a superposition of spacetimes.** Two different spacetimes from the quantum theory belong to states that become orthogonal at large scales. The clocks at rest can tell them apart. The law of motion of the clocks is the same operator for all states of the geometry, so it also holds for a superposition. In each part the clock then moves by the proper time of that part. The clock alone is no longer in a pure state. One can choose its place, its energy and the time so that it shows no time at all, although it would keep time without loss in each of the two spacetimes. -/
namespace Superposed
open Swaps Mirror Weave Entries Glide Evolve Faithful Regained Adjoined Paced Applied Clocks Proper Definite Readings
open Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

/-- **States that show different values of one observable are orthogonal in the limit.** -/
theorem apart {u u' : ℝ → Waves} {A : ℝ → Space →L[ℂ] Space} (self : ∀ c, IsSelfAdjoint (A c)) {x x' : ℝ} (h : Steady u A (x : ℂ)) (h' : Steady u' A (x' : ℂ)) (ne : x ≠ x') :
    (fun c => ⟪into (u c), into (u' c)⟫_ℂ) =o[atTop] fun c => ‖u c‖ * ‖u' c‖ := by
  have n : (x' - x : ℂ) ≠ 0 := sub_ne_zero.mpr fun e => ne (Complex.ofReal_injective e).symm
  have e : ∀ c, ⟪into (u c), into (u' c)⟫_ℂ = (x' - x : ℂ)⁻¹ * (⟪A c (into (u c)) - (x : ℂ) • into (u c), into (u' c)⟫_ℂ - ⟪into (u c), A c (into (u' c)) - (x' : ℂ) • into (u' c)⟫_ℂ) := fun c => by
    have s : ⟪A c (into (u c)), into (u' c)⟫_ℂ = ⟪into (u c), A c (into (u' c))⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, (ContinuousLinearMap.isSelfAdjoint_iff'.mp (self c))]
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, s, Complex.conj_ofReal]
    field_simp
    ring
  have one : (fun c => ⟪A c (into (u c)) - (x : ℂ) • into (u c), into (u' c)⟫_ℂ) =o[atTop] fun c => ‖u c‖ * ‖u' c‖ := by
    refine (isBigO_of_le _ fun c => ?_).trans_isLittleO ((h.acts.norm_left.norm_right).mul_isBigO (isBigO_refl (fun c => ‖into (u' c)‖) atTop)) |>.congr_right fun c => by rw [into.norm_map, into.norm_map]
    rw [norm_mul, norm_norm, norm_norm]
    exact norm_inner_le_norm _ _
  have two : (fun c => ⟪into (u c), A c (into (u' c)) - (x' : ℂ) • into (u' c)⟫_ℂ) =o[atTop] fun c => ‖u c‖ * ‖u' c‖ := by
    refine (isBigO_of_le _ fun c => ?_).trans_isLittleO ((isBigO_refl (fun c => ‖into (u c)‖) atTop).mul_isLittleO (h'.acts.norm_left.norm_right)) |>.congr_right fun c => by rw [into.norm_map, into.norm_map]
    rw [norm_mul, norm_norm, norm_norm]
    exact norm_inner_le_norm _ _
  exact ((one.sub two).const_mul_left _).congr_left fun c => (e c).symm

/-- Some clock at rest shows different times in the two spacetimes. -/
def Told (H γ H' γ' : ℝ → ℝ → ℝ) : Prop := ∃ ρ, 0 < ρ ∧ ∃ T, 0 ≤ T ∧ proper H γ ρ T ≠ proper H' γ' ρ T

section two
variable {u u' : ℝ → Waves} {M M' : Bool → Bool → ℝ → ℂ} {E E' : ℝ} {H γ H' γ' : ℝ → ℝ → ℝ} (g : Known u M E H γ) (g' : Known u' M' E' H' γ') (told : Told H γ H' γ')
include g g' told

omit g g' in
/-- This clock runs at different rates at some instant. -/
theorem some_rate : ∃ ρ, 0 < ρ ∧ ∃ τ, swift H γ ρ τ ≠ swift H' γ' ρ τ := by
  obtain ⟨ρ, ρ0, T, -, n⟩ := told
  by_contra h
  push_neg at h
  exact n (intervalIntegral.integral_congr fun t _ => h ρ ρ0 t)

/-- **Different spacetimes belong to orthogonal states at large scales.** -/
theorem spacetimes_apart : (fun c => ⟪into (u c), into (u' c)⟫_ℂ) =o[atTop] fun c => ‖u c‖ * ‖u' c‖ := by
  obtain ⟨ρ, ρ0, τ, n⟩ := some_rate told
  have l : Tendsto (fun N => pace M N (ρ, τ) - pace M' N (ρ, τ)) atTop (𝓝 (swift H γ ρ τ - swift H' γ' ρ τ)) := (pace_limit g ρ0 τ).sub (pace_limit g' ρ0 τ)
  obtain ⟨N, h, h', d⟩ := ((rate_sharp g (by norm_num : (1 : ℝ) / 2 < 1) ρ0 τ).and ((rate_sharp g' (by norm_num : (1 : ℝ) / 2 < 1) ρ0 τ).and (l.eventually_ne (sub_ne_zero.mpr n)))).exists
  obtain ⟨Λ, h, h'⟩ := (h.and h').exists
  exact apart (fun c => rate_self _ N Λ _ c) h h' (sub_ne_zero.mp d)
end two

/-- The state of the geometry with length one. -/
noncomputable def unit (u : ℝ → Waves) (c : ℝ) : Space := ((‖u c‖⁻¹ : ℝ) : ℂ) • into (u c)

theorem unit_norm {u : ℝ → Waves} (h : ∀ᶠ c in atTop, u c ≠ 0) : ∀ᶠ c in atTop, ‖unit u c‖ = 1 := by
  filter_upwards [h] with c h
  have := norm_pos_iff.mpr h
  rw [unit, norm_smul, into.norm_map, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ this.ne']

section many
variable {K : Type*} [Fintype K] {u : K → ℝ → Waves} {M : K → Bool → Bool → ℝ → ℂ} {E : K → ℝ} {H γ : K → ℝ → ℝ → ℝ} (g : ∀ k, Known (u k) (M k) (E k) (H k) (γ k)) (a : K → ℂ)
variable {L : Type*} [Fintype L] {m : ℕ} {b : ℝ} (hb : 1 / 2 < b)

/-- **A superposition of spacetimes** with the amplitudes `a`. -/
noncomputable def mixed (u : K → ℝ → Waves) (a : K → ℂ) (c : ℝ) : Space := ∑ k, a k • unit (u k) c

/-- The geometry in a superposition, and next to each part the clocks after the proper times of that part. -/
noncomputable def branched (u : K → ℝ → Waves) (H γ : K → ℝ → ℝ → ℝ) (a : K → ℂ) (ρ : Fin m → ℝ) (T : ℝ) (ε : L → Fin m → ℝ) (φ : L → ℂ) (c : ℝ) : World L := ∑ k, a k • beside (after ε (fun j => proper (H k) (γ k) (ρ j) T) φ) (unit (u k) c)

theorem journey_add (N : ℕ) (Λ : ℝ) (ρ : Fin m → ℝ) (T : ℝ) (n : ℕ) (ε : Fin m → ℝ) (c : ℝ) (v w : Space) : journey hb N Λ ρ T n ε c (v + w) = journey hb N Λ ρ T n ε c v + journey hb N Λ ρ T n ε c w := by
  unfold journey
  induction order n m with
  | nil => rfl
  | cons i l ih => exact (congrArg _ ih).trans (map_add _ _ _)

theorem journey_smul (N : ℕ) (Λ : ℝ) (ρ : Fin m → ℝ) (T : ℝ) (n : ℕ) (ε : Fin m → ℝ) (c : ℝ) (k : ℂ) (v : Space) : journey hb N Λ ρ T n ε c (k • v) = k • journey hb N Λ ρ T n ε c v := by
  unfold journey
  induction order n m with
  | nil => rfl
  | cons i l ih => exact (congrArg _ ih).trans (map_smul _ _ _)

/-- The motion of the whole as a linear map. -/
noncomputable def motion (N : ℕ) (Λ : ℝ) (ρ : Fin m → ℝ) (T : ℝ) (n : ℕ) (ε : L → Fin m → ℝ) (c : ℝ) : World L →ₗ[ℂ] World L where
  toFun := evolve hb N Λ ρ T n ε c
  map_add' v w := by
    ext l
    exact journey_add hb N Λ ρ T n (ε l) c (v l) (w l)
  map_smul' k v := by
    ext l
    exact journey_smul hb N Λ ρ T n (ε l) c k (v l)

theorem beside_smul (φ : L → ℂ) (k : ℂ) (v : Space) : beside φ (k • v) = k • beside φ v := by
  ext l
  exact smul_comm _ _ _

theorem beside_sum (φ : L → ℂ) (v : K → Space) : beside φ (∑ k, v k) = ∑ k, beside φ (v k) := by
  have : beside φ (∑ k, v k) = WithLp.toLp 2 (∑ k, fun l => φ l • v k) := by
    unfold beside
    congr 1
    funext l
    rw [Finset.smul_sum, Finset.sum_apply]
  rw [this]
  exact map_sum (WithLp.linearEquiv 2 ℂ (L → Space)).symm _ _

include g

/-- **The clocks in a superposition of spacetimes.** The motion does not know which spacetime it finds. In each part of the superposition the clocks move by the proper times of that part. -/
theorem superposed {ρ : Fin m → ℝ} (ρ0 : ∀ j, 0 < ρ j) (ε : L → Fin m → ℝ) (φ : L → ℂ) {T : ℝ} (T0 : 0 ≤ T) {η : ℝ} (η0 : 0 < η) :
    ∀ᶠ n in atTop, ∀ᶠ N in atTop, ∀ᶠ Λ in atTop, ∀ᶠ c in atTop, ‖evolve hb N Λ ρ T n ε c (beside φ (mixed u a c)) - branched u H γ a ρ T ε φ c‖ ≤ η := by
  let A := ∑ k, ‖a k‖
  have A0 : 0 ≤ A := Finset.sum_nonneg fun k _ => norm_nonneg _
  filter_upwards [eventually_all.mpr fun k => clocks_show (g k) hb ρ0 ε φ T0 (by positivity : 0 < η / (A + 1))] with n h
  filter_upwards [eventually_all.mpr h] with N h
  filter_upwards [eventually_all.mpr h] with Λ h
  filter_upwards [eventually_all.mpr h, eventually_all.mpr fun k => (g k).there] with c h ne
  have e : evolve hb N Λ ρ T n ε c (beside φ (mixed u a c)) = ∑ k, a k • ((‖u k c‖⁻¹ : ℝ) : ℂ) • evolve hb N Λ ρ T n ε c (beside φ (into (u k c))) := by
    show motion hb N Λ ρ T n ε c _ = ∑ k, a k • _ • motion hb N Λ ρ T n ε c _
    rw [mixed, beside_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [unit, beside_smul, beside_smul, map_smul, map_smul]
  rw [e, branched, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun k => ‖a k‖ * (η / (A + 1))) fun k _ => ?_).trans ?_)
  · rw [unit, beside_smul, ← smul_sub, ← smul_sub, norm_smul, norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have p := norm_pos_iff.mpr (ne k)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ p, mul_comm]
    exact h k
  · rw [← Finset.sum_mul]
    show A * (η / (A + 1)) ≤ η
    rw [show A * (η / (A + 1)) = η * (A / (A + 1)) by ring]
    exact mul_le_of_le_one_right η0.le ((div_le_one (by positivity)).mpr (by linarith))

omit g in
/-- The state of the clocks alone: the geometry is left out by a trace. -/
noncomputable def alone (Ψ : World L) (l l' : L) : ℂ := ⟪Ψ l', Ψ l⟫_ℂ

omit g in
theorem alone_near (Ψ Ψ' : World L) (l l' : L) : ‖alone Ψ l l' - alone Ψ' l l'‖ ≤ ‖Ψ - Ψ'‖ * (‖Ψ‖ + ‖Ψ'‖) := by
  have e : alone Ψ l l' - alone Ψ' l l' = ⟪(Ψ - Ψ') l', Ψ l⟫_ℂ + ⟪Ψ' l', (Ψ - Ψ') l⟫_ℂ := by
    rw [PiLp.sub_apply, PiLp.sub_apply, inner_sub_left, inner_sub_right, alone, alone]
    ring
  have c := fun (Φ : World L) l => PiLp.norm_apply_le Φ l
  rw [e, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul (c _ _) (c _ _) (norm_nonneg _) (norm_nonneg _))) ?_)
  rw [mul_comm]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (c _ _) (c _ _) (norm_nonneg _) (norm_nonneg _))

omit g in
theorem beside_norm (φ : L → ℂ) (v : Space) : ‖beside φ v‖ ≤ (∑ l, ‖φ l‖) * ‖v‖ := by
  refine (world_norm _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun l _ => (norm_smul _ _).le

omit [Fintype L] g in
theorem after_norm (ε : L → Fin m → ℝ) (s : Fin m → ℝ) (φ : L → ℂ) (l : L) : ‖after ε s φ l‖ = ‖φ l‖ := by
  rw [after, norm_mul, show -Complex.I * ((∑ j, ε l j * s j : ℝ) : ℂ) = ((-∑ j, ε l j * s j : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem parts_norm (ρ : Fin m → ℝ) (T : ℝ) (ε : L → Fin m → ℝ) (φ : L → ℂ) : ∀ᶠ c in atTop, ‖branched u H γ a ρ T ε φ c‖ ≤ (∑ k, ‖a k‖) * ∑ l, ‖φ l‖ := by
  filter_upwards [eventually_all.mpr fun k => unit_norm (g k).there] with c h
  rw [branched, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left ((beside_norm _ _).trans ?_) (norm_nonneg _)
  rw [h k, mul_one]
  exact (Finset.sum_congr rfl fun l _ => after_norm ε _ φ l).le

/-- **What is left for the clocks alone.** The parts of the superposition do not interfere, for they belong to different spacetimes. -/
theorem parts_alone (told : ∀ k k', k ≠ k' → Told (H k) (γ k) (H k') (γ k')) (ρ : Fin m → ℝ) (T : ℝ) (ε : L → Fin m → ℝ) (φ : L → ℂ) (l l' : L) :
    Tendsto (fun c => alone (branched u H γ a ρ T ε φ c) l l') atTop (𝓝 (∑ k, (‖a k‖ ^ 2 : ℝ) * (after ε (fun j => proper (H k) (γ k) (ρ j) T) φ l * conj (after ε (fun j => proper (H k) (γ k) (ρ j) T) φ l')))) := by
  classical
  let w := fun k l => a k * after ε (fun j => proper (H k) (γ k) (ρ j) T) φ l
  have e : ∀ c, alone (branched u H γ a ρ T ε φ c) l l' = ∑ k, ∑ k', conj (w k l') * w k' l * ⟪unit (u k) c, unit (u k') c⟫_ℂ := fun c => by
    have p : ∀ l, branched u H γ a ρ T ε φ c l = ∑ k, w k l • unit (u k) c := fun l => by
      have := map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : L => Space) l) (fun k => a k • beside (after ε (fun j => proper (H k) (γ k) (ρ j) T) φ) (unit (u k) c)) Finset.univ
      exact this.trans (Finset.sum_congr rfl fun k _ => smul_smul (a k) (after ε (fun j => proper (H k) (γ k) (ρ j) T) φ l) (unit (u k) c))
    rw [alone, p, p, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [inner_smul_left, inner_smul_right, ← mul_assoc]
  have one : ∀ k k', Tendsto (fun c => ⟪unit (u k) c, unit (u k') c⟫_ℂ) atTop (𝓝 (if k = k' then 1 else 0)) := fun k k' => by
    split_ifs with h
    · subst h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [unit_norm (g k).there] with c h
      rw [inner_self_eq_norm_sq_to_K, h]
      simp
    · have o := (spacetimes_apart (g k) (g k') (told k k' h)).norm_left.tendsto_div_nhds_zero
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (o.congr fun c => ?_)
      rw [unit, unit, inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.conj_ofReal, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      rw [div_eq_mul_inv, mul_inv]
      ring
  have t : Tendsto (fun c => alone (branched u H γ a ρ T ε φ c) l l') atTop (𝓝 (∑ k, ∑ k', conj (w k l') * w k' l * if k = k' then 1 else 0)) := by
    simp only [e]
    exact tendsto_finset_sum _ fun k _ => tendsto_finset_sum _ fun k' _ => (one k k').const_mul _
  convert t using 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun k' _ h => by rw [if_neg (Ne.symm h), mul_zero]) (fun h => absurd (Finset.mem_univ k) h), if_pos rfl, mul_one]
  show _ = conj (a k * after _ _ _ _) * (a k * after _ _ _ _)
  rw [map_mul, show ((‖a k‖ ^ 2 : ℝ) : ℂ) = a k * conj (a k) by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]]
  ring

/-- **The clocks alone in a superposition of spacetimes.** Their state is a mixture. Each spacetime comes in with its probability and with its own proper times. -/
theorem clocks_alone (told : ∀ k k', k ≠ k' → Told (H k) (γ k) (H k') (γ k')) {ρ : Fin m → ℝ} (ρ0 : ∀ j, 0 < ρ j) (ε : L → Fin m → ℝ) (φ : L → ℂ) {T : ℝ} (T0 : 0 ≤ T) (l l' : L) {η : ℝ} (η0 : 0 < η) :
    ∀ᶠ n in atTop, ∀ᶠ N in atTop, ∀ᶠ Λ in atTop, ∀ᶠ c in atTop, ‖alone (evolve hb N Λ ρ T n ε c (beside φ (mixed u a c))) l l' - ∑ k, (‖a k‖ ^ 2 : ℝ) * (after ε (fun j => proper (H k) (γ k) (ρ j) T) φ l * conj (after ε (fun j => proper (H k) (γ k) (ρ j) T) φ l'))‖ ≤ η := by
  let B := (∑ k, ‖a k‖) * ∑ l, ‖φ l‖
  have B0 : 0 ≤ B := mul_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _) (Finset.sum_nonneg fun l _ => norm_nonneg _)
  let δ := min 1 (η / (2 * (2 * B + 1)))
  have δ0 : 0 < δ := lt_min one_pos (by positivity)
  filter_upwards [superposed g a hb ρ0 ε φ T0 δ0] with n h
  filter_upwards [h] with N h
  filter_upwards [h] with Λ h
  have t := tendsto_iff_norm_sub_tendsto_zero.mp (parts_alone g a told ρ T ε φ l l')
  filter_upwards [h, parts_norm g a ρ T ε φ, t.eventually_le_const (by positivity : 0 < η / 2)] with c h p q
  set Ψ := evolve hb N Λ ρ T n ε c (beside φ (mixed u a c))
  set Ψ' := branched u H γ a ρ T ε φ c
  have big : ‖Ψ‖ ≤ B + 1 := by
    have := norm_le_norm_add_norm_sub' Ψ Ψ'
    linarith [min_le_left 1 (η / (2 * (2 * B + 1)))]
  have near : ‖alone Ψ l l' - alone Ψ' l l'‖ ≤ η / 2 := by
    refine (alone_near _ _ l l').trans ((mul_le_mul (h.trans (min_le_right _ _)) (add_le_add big p) (by positivity) (by positivity)).trans (le_of_eq ?_))
    show η / (2 * (2 * B + 1)) * (B + 1 + B) = η / 2
    field_simp
    ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ (alone Ψ' l l') _).trans ?_
  linarith
end many

/-- One clock with two energies, `0` and `ω`. -/
def levels (ω : ℝ) (l : Bool) (_ : Fin 1) : ℝ := if l then ω else 0

/-- Its state at the start: both energies with the same amplitude. -/
noncomputable def start (_ : Bool) : ℂ := ((√2)⁻¹ : ℝ)

/-- **Time is undecided in a superposition of spacetimes.** Take two states with definite spacetimes, and suppose that some clock at rest tells the spacetimes apart. There is a place, a time and a clock with two energies with the following property. Let the geometry be in the superposition with the amplitudes `a true` and `a false`. Then what the clock alone still shows of its motion has the size `|‖a true‖² - ‖a false‖²| / 2`. In one spacetime alone this is `1/2`, the most that is possible. With equal amplitudes it is zero: the clock shows no time. -/
theorem undecided {u : Bool → ℝ → Waves} {M : Bool → Bool → Bool → ℝ → ℂ} {E : Bool → ℝ} {H γ : Bool → ℝ → ℝ → ℝ} (g : ∀ k, Known (u k) (M k) (E k) (H k) (γ k)) (one : Told (H true) (γ true) (H false) (γ false)) {b : ℝ} (hb : 1 / 2 < b) :
    ∃ ρ, 0 < ρ ∧ ∃ T, 0 ≤ T ∧ ∃ ω, 0 < ω ∧ ∀ (a : Bool → ℂ) (η : ℝ), 0 < η → ∀ᶠ n in atTop, ∀ᶠ N in atTop, ∀ᶠ Λ in atTop, ∀ᶠ c in atTop,
      |‖alone (evolve hb N Λ (fun _ => ρ) T n (levels ω) c (beside start (mixed u a c))) true false‖ - |‖a true‖ ^ 2 - ‖a false‖ ^ 2| / 2| ≤ η := by
  obtain ⟨ρ, ρ0, T, T0, d⟩ := id one
  let s := fun k => proper (H k) (γ k) ρ T
  have d' : s true - s false ≠ 0 := sub_ne_zero.mpr d
  refine ⟨ρ, ρ0, T, T0, Real.pi / |s true - s false|, div_pos Real.pi_pos (abs_pos.mpr d'), fun a η η0 => ?_⟩
  set ω := Real.pi / |s true - s false|
  have told : ∀ k k', k ≠ k' → Told (H k) (γ k) (H k') (γ k') := by
    intro k k' h
    cases k <;> cases k'
    · exact absurd rfl h
    · obtain ⟨ρ, r, T, t, n⟩ := one
      exact ⟨ρ, r, T, t, n.symm⟩
    · exact one
    · exact absurd rfl h
  have turn : Complex.exp (-Complex.I * (ω * s true : ℝ)) = -Complex.exp (-Complex.I * (ω * s false : ℝ)) := by
    have w : ω * (s true - s false) = Real.pi ∨ ω * (s true - s false) = -Real.pi := by
      rcases abs_choice (s true - s false) with h | h
      · left; simp only [ω]; rw [h]; field_simp
      · right; simp only [ω]; rw [h]; field_simp
    have e : -Complex.I * (ω * s true : ℝ) = -Complex.I * (ω * s false : ℝ) + -Complex.I * (ω * (s true - s false) : ℝ) := by push_cast; ring
    rw [e, Complex.exp_add]
    have h : Complex.exp (-Complex.I * (ω * (s true - s false) : ℝ)) = -1 := by
      rcases w with w | w
      · rw [w, show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      · rw [w, show -Complex.I * ((-Real.pi : ℝ) : ℂ) = Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
    rw [h]; ring
  have value : ‖∑ k, (‖a k‖ ^ 2 : ℝ) * (after (levels ω) (fun _ : Fin 1 => s k) start true * conj (after (levels ω) (fun _ : Fin 1 => s k) start false))‖ = |‖a true‖ ^ 2 - ‖a false‖ ^ 2| / 2 := by
    have r : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]; push_cast; ring
    have f : ∀ k, after (levels ω) (fun _ : Fin 1 => s k) start true * conj (after (levels ω) (fun _ : Fin 1 => s k) start false) = Complex.exp (-Complex.I * (ω * s k : ℝ)) * (1 / 2) := fun k => by
      simp only [after, levels, start, Finset.univ_unique, Finset.sum_singleton, if_true, Bool.false_eq_true, if_false, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.conj_ofReal]
      rw [mul_assoc, r]
    rw [Fintype.sum_bool, f, f, turn]
    have g : ((‖a true‖ ^ 2 : ℝ) : ℂ) * (-Complex.exp (-Complex.I * (ω * s false : ℝ)) * (1 / 2)) + ((‖a false‖ ^ 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * (ω * s false : ℝ)) * (1 / 2)) = ((-((‖a true‖ ^ 2 - ‖a false‖ ^ 2) / 2) : ℝ) : ℂ) * Complex.exp (((-(ω * s false) : ℝ) : ℂ) * Complex.I) := by
      rw [show (((-(ω * s false) : ℝ) : ℂ) * Complex.I) = -Complex.I * (ω * s false : ℝ) by push_cast; ring]
      push_cast
      ring
    rw [g, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_two]
  have all := clocks_alone g a hb told (ρ := fun _ : Fin 1 => ρ) (fun _ => ρ0) (levels ω) start T0 true false η0
  filter_upwards [all] with n h
  filter_upwards [h] with N h
  filter_upwards [h] with Λ h
  filter_upwards [h] with c h
  rw [← value]
  exact (abs_norm_sub_norm_le _ _).trans h

/-- **Two different spacetimes with both polarizations are told apart by a clock.** -/
theorem told_turned {α ν α' ν' : ℝ} (α0 : 0 < α) (ν0 : 0 < ν) (α0' : 0 < α') (ν0' : 0 < ν') (ne : (α, ν) ≠ (α', ν')) : Told (Entire.height α ν) (fun τ ρ => Tempo.tempo α ν ρ τ) (Entire.height α' ν') (fun τ ρ => Tempo.tempo α' ν' ρ τ) := by
  by_contra h
  simp only [Told] at h
  push_neg at h
  obtain ⟨a, b, -⟩ := relations_fix (θ := id) α0 ν0 α0' ν0' fun ρ r T t => (h ρ r T t).symm
  exact ne (by rw [a, b])

/-- **Two different spacetimes with pulses are told apart by a clock.** -/
theorem told_pulses {L L' : List (ℂ × ℝ)} (hL : ∀ p ∈ L, 0 < p.1.re) (hL' : ∀ p ∈ L', 0 < p.1.re) (ne : Curvature.metric (tall L) (quick L) ≠ Curvature.metric (tall L') (quick L')) : Told (tall L) (quick L) (tall L') (quick L') := by
  by_contra h
  simp only [Told] at h
  push_neg at h
  exact ne (pulses_fix (θ := id) hL hL' fun ρ r T t => (h ρ r T t).symm).1.symm

#print axioms apart
#print axioms some_rate
#print axioms spacetimes_apart
#print axioms unit_norm
#print axioms journey_add
#print axioms journey_smul
#print axioms beside_smul
#print axioms beside_sum
#print axioms superposed
#print axioms alone_near
#print axioms beside_norm
#print axioms after_norm
#print axioms parts_norm
#print axioms parts_alone
#print axioms clocks_alone
#print axioms undecided
#print axioms told_turned
#print axioms told_pulses
end Superposed
