import Anyfront

/- **A state without time contains only the histories that relativity allows, at every order.**

In relativity Hamilton's function is zero in every universe. For the size of space this is Friedmann's equation. Motions for which it is not zero are forbidden.

**What is proved** (`any_true`). Take any equation without time with a smooth metric, shift and potential, and any continuous state that obeys it near some place. Ask the state about a motion, given by a place, a momentum and a packet around them. Let `E` be the value of Hamilton's function there. Then the size of the answer is at most `C / (E √K) ^ N` times the weight of the state near this place, for every power `N` that the smoothness allows. So the answer to a question about a forbidden motion falls faster than any power of `1 / K`.

The place and the momentum may change with a number `s` in any continuous way. They do not have to be a history. So one constant serves for a whole range of places and momenta.

What this does not show. It does not say how large the answer is for an allowed motion. The constant grows with the power `N`. -/
namespace Anytrue
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution Anytime Anyfront

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **A question to the state**: a place, a momentum and the width of a packet, that change with a number `s` in any continuous way. -/
structure Look (T : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) : Prop where
  place : ContinuousOn q₀ (Icc 0 T)
  push : ContinuousOn p (Icc 0 T)
  width : ContinuousOn M (Icc 0 T)
  even : ∀ s ∈ Icc 0 T, ∀ i j, M s i j = M s j i
  held : Held T M

/-- A history with its packet is such a question. -/
theorem Look.of {L : Law ι W} {T : ℝ} {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) : Look T q₀ p M where
  place := y.cont
  push := y.cont_p
  width := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => fun s hs => (g.width s hs i j).continuousAt.continuousWithinAt
  even s _ := g.even s
  held := g.held

omit [Fintype ι] [DecidableEq ι] in
theorem bar_cont : Continuous (bar : (ι → ι → ℂ) → ι → ι → ℂ) := by
  have := Complex.continuous_conj
  unfold bar
  fun_prop

omit [DecidableEq ι] in
theorem Look.now {T : ℝ} {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} (k : Look T q₀ p M) : ContinuousOn (fun s => ((q₀ s, p s, bar (M s)) : Now ι)) (Icc 0 T) :=
  k.place.prodMk (k.push.prodMk (bar_cont.comp_continuousOn k.width))

omit [DecidableEq ι] in
theorem Look.path {T : ℝ} {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} (k : Look T q₀ p M) : ContinuousOn (here q₀ p M) (Icc 0 T) := k.now.prodMk continuousOn_const

/-- The packet can be put into the equation without time. -/
theorem wave_tests {T R : ℝ} (R0 : 0 < R) (K : ℝ) (c : ℂ) (A : ℝ) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} (k : Look T q₀ p M) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Test (tube T R q₀) (fun q => wave K R c A (p s) (bar (M s)) (q - q₀ s)) (fun i q => wave₁ K R c A (p s) (bar (M s)) i (q - q₀ s)) (fun i j q => mixed K R c A (p s) (bar (M s)) i j (q - q₀ s)) := by
  have even : ∀ i j, bar (M s) i j = bar (M s) j i := fun i j => by rw [bar, bar, k.even s hs i j]
  have all : Continuous fun q : ι → ℝ => (c, A, p s, bar (M s), q - q₀ s) := by fun_prop
  have w : Continuous fun q : ι → ℝ => wave K R c A (p s) (bar (M s)) (q - q₀ s) := by
    have := cut_cont R
    unfold wave phase bend far
    fun_prop
  refine ⟨w, fun i => (wave₁_cont K R i).comp all, fun i j => (mixed_cont K R i j).comp all, fun q hq => ?_, fun i q hq => ?_, fun i j q hq => ?_, fun i => wave_side K R c even (q₀ s) i, fun i j => wave₁_mixed K R c even (q₀ s) i j⟩
  · rw [wave, (cuts_out R0 hs hq).1]; simp
  · obtain ⟨z, z₁, -⟩ := cuts_out R0 hs hq
    simp [wave₁, side, z, z₁]
  · obtain ⟨z, z₁, z₂⟩ := cuts_out R0 hs hq
    simp [mixed, mix, side, z, z₁, z₂]

omit [DecidableEq ι] in
/-- Hamilton's function at the history itself. -/
theorem around_one (L : Law ι W) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (s : ℝ) (x : Now ι × (ι → ℝ)) : given (around L) (here q₀ p M s) 1 x = (ham L (p s) (q₀ s) : ℂ) := by
  rw [given, Finset.sum_range_one, iteratedFDeriv_zero_apply]
  have e : pace (p s) (bar (M s)) 0 = fun i => (p s i : ℂ) := funext fun i => by simp [pace, bend]
  rw [Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
  simp only [here, around, add_zero, e, symbol, ham]
  push_cast
  ring

/-- Something (`G`) that depends on the distance and on what one asks for, seen through the packet times some distances. -/
noncomputable def thru (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (Ψ : (ι → ℝ) → W) (s : ℝ) (l : List ι) (G : Now ι × (ι → ℝ) → ℂ) : W :=
  ∫ q, ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • (G ((q₀ s, p s, bar (M s)), q - q₀ s) • Ψ q)
/-- Something (`ρ`) that the slopes of the cut add. -/
noncomputable def border (K : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (Ψ : (ι → ℝ) → W) (s : ℝ) (l : List ι) (ρ : ℝ × ℝ × (ι → ℝ) → ℂ) : W :=
  ∫ q, ((front K l (q - q₀ s) : ℂ) * ((starRingEnd ℂ) (c s) * (Complex.exp (-(Complex.I * K * phase (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s))) * ρ (K⁻¹, s, q - q₀ s)))) • Ψ q

section
variable [CompleteSpace W]

/-- **Something smooth seen through the packet times some distances** is not larger than the neighbours of the answer. -/
theorem level (m : ℕ) {n : ℕ} {G : Now ι × (ι → ℝ) → ℂ} (smooth : ContDiff ℝ (n + 1 : ℕ) G) {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} (k : Look T q₀ p M) (c : ℝ → ℂ) (A : ℝ → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, l'.length ≤ n + m → ‖beside K R q₀ p M c A Ψ s l'‖ ≤ B) →
      ‖thru K R q₀ p M c A Ψ s l G‖ ≤ C * (B + weight K R q₀ M c Ψ s / √K ^ n) := by
  obtain ⟨C, C0, h⟩ := beside_part (scale W) m (a := 0) (n := n) (by omega) smooth R0 k.path (away ι) (p := p) (c := c) (A := A) k.held
  refine ⟨C, C0, fun K K1 Ψ cΨ s hs l hl B B0 hB => ?_⟩
  have e := h K K1 Ψ cΨ s hs l hl B B0 fun l' _ hl' => hB l' hl'
  have g0 : ∀ x, given G (here q₀ p M s) 0 x = 0 := fun x => by rw [given, Finset.sum_range_zero]
  simp only [g0, sub_zero, scale_apply, here_away] at e
  refine e.trans ?_
  have r1 : 1 ≤ √K := Real.one_le_sqrt.mpr K1
  have w0 := weight_nonneg K R q₀ M c Ψ s
  have d : weight K R q₀ M c Ψ s / √K ^ (n + 1) ≤ weight K R q₀ M c Ψ s / √K ^ n := div_le_div_of_nonneg_left w0 (by positivity) (pow_le_pow_right₀ r1 (by omega))
  rw [pow_zero, div_one, mul_add, div_mul_eq_mul_div, mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left d C0)

/-- The same for the energy of the content. -/
theorem level_energy (m : ℕ) {n : ℕ} {G : (ι → ℝ) → W →L[ℂ] W} (smooth : ContDiff ℝ (n + 1 : ℕ) G) {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} (k : Look T q₀ p M) (c : ℝ → ℂ) (A : ℝ → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, l'.length ≤ n + m → ‖beside K R q₀ p M c A Ψ s l'‖ ≤ B) →
      ‖∫ q, ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • G q (Ψ q)‖ ≤ C * (B + weight K R q₀ M c Ψ s / √K ^ n) := by
  obtain ⟨C, C0, h⟩ := beside_part (ContinuousLinearMap.id ℝ (W →L[ℂ] W)) m (a := 0) (n := n) (by omega) smooth R0 k.place (ContinuousLinearMap.id ℝ (ι → ℝ)) (p := p) (c := c) (A := A) k.held
  refine ⟨C, C0, fun K K1 Ψ cΨ s hs l hl B B0 hB => ?_⟩
  have e := h K K1 Ψ cΨ s hs l hl B B0 fun l' _ hl' => hB l' hl'
  have g0 : ∀ x, given G (q₀ s) 0 x = 0 := fun x => by rw [given, Finset.sum_range_zero]
  have back : ∀ q : ι → ℝ, q₀ s + (q - q₀ s) = q := fun q => add_sub_cancel _ _
  simp only [g0, sub_zero, ContinuousLinearMap.id_apply, back] at e
  refine e.trans ?_
  have r1 : 1 ≤ √K := Real.one_le_sqrt.mpr K1
  have w0 := weight_nonneg K R q₀ M c Ψ s
  have d : weight K R q₀ M c Ψ s / √K ^ (n + 1) ≤ weight K R q₀ M c Ψ s / √K ^ n := div_le_div_of_nonneg_left w0 (by positivity) (pow_le_pow_right₀ r1 (by omega))
  rw [pow_zero, div_one, mul_add, div_mul_eq_mul_div, mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left d C0)

/-- Hamilton's function beyond its value at the history has one more factor `1 / √K`. -/
theorem level_one (m : ℕ) {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} (k : Look T q₀ p M) (c : ℝ → ℂ) (A : ℝ → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, l'.length ≤ n + m → ‖beside K R q₀ p M c A Ψ s l'‖ ≤ B) →
      ‖thru K R q₀ p M c A Ψ s l fun z => around L z - ham L (p s) (q₀ s)‖ ≤ C / √K * (B + weight K R q₀ M c Ψ s / √K ^ n) := by
  obtain ⟨C, C0, h⟩ := beside_part (scale W) m (a := 1) (n := n) (by omega) ((around_smooth o).of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 3))) R0 k.path (away ι) (p := p) (c := c) (A := A) k.held
  refine ⟨C, C0, fun K K1 Ψ cΨ s hs l hl B B0 hB => ?_⟩
  have e := h K K1 Ψ cΨ s hs l hl B B0 fun l' _ hl' => hB l' hl'
  simp only [around_one, scale_apply, here_away] at e
  refine e.trans_eq ?_
  have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
  rw [pow_one, pow_succ]
  field_simp
end

/-- The number `φ`, that depends on the heavy variables, times the state can be added up and gives `I`. -/
def Adds (Ψ : (ι → ℝ) → W) (φ : (ι → ℝ) → ℂ) (I : W) : Prop := Integrable (fun q => φ q • Ψ q) ∧ ∫ q, φ q • Ψ q = I

omit [DecidableEq ι] in
theorem Adds.add {Ψ : (ι → ℝ) → W} {φ φ' : (ι → ℝ) → ℂ} {I I' : W} (h : Adds Ψ φ I) (h' : Adds Ψ φ' I') : Adds Ψ (fun q => φ q + φ' q) (I + I') := by
  refine ⟨?_, ?_⟩
  · simp only [add_smul]
    exact h.1.add h'.1
  · simp only [add_smul]
    rw [integral_add h.1 h'.1, h.2, h'.2]

omit [DecidableEq ι] in
theorem Adds.mul {Ψ : (ι → ℝ) → W} {φ : (ι → ℝ) → ℂ} {I : W} (h : Adds Ψ φ I) (a : ℂ) : Adds Ψ (fun q => a * φ q) (a • I) := by
  refine ⟨?_, ?_⟩
  · simp only [mul_smul]
    exact h.1.smul a
  · simp only [mul_smul]
    rw [integral_smul, h.2]

omit [DecidableEq ι] in
theorem Adds.sum {α : Type*} [Fintype α] {Ψ : (ι → ℝ) → W} {φ : α → (ι → ℝ) → ℂ} {I : α → W} (h : ∀ a, Adds Ψ (φ a) (I a)) : Adds Ψ (fun q => ∑ a, φ a q) (∑ a, I a) := by
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_smul]
    exact integrable_finset_sum _ fun a _ => (h a).1
  · simp only [Finset.sum_smul]
    rw [integral_finset_sum _ fun a _ => (h a).1]
    exact Finset.sum_congr rfl fun a _ => (h a).2

omit [DecidableEq ι] in
theorem thru_adds {R : ℝ} (R0 : 0 < R) (K : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) (s : ℝ) (l : List ι) {G : Now ι × (ι → ℝ) → ℂ} (cG : Continuous G) :
    Adds Ψ (fun q => (front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q) * G ((q₀ s, p s, bar (M s)), q - q₀ s)) (thru K R q₀ p M c A Ψ s l G) := by
  have c' : Continuous fun q : ι → ℝ => G ((q₀ s, p s, bar (M s)), q - q₀ s) := cG.comp (by fun_prop)
  have := beside_adds R0 K q₀ p M c A s l (c'.smul cΨ)
  refine ⟨?_, ?_⟩
  · simpa only [mul_smul] using this
  · simp only [thru, mul_smul]

omit [DecidableEq ι] in
theorem border_adds {K : ℝ} (K1 : 1 ≤ K) {T R : ℝ} (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) {s : ℝ} (hs : s ∈ Icc 0 T) (l : List ι)
    {ρ : ℝ × ℝ × (ι → ℝ) → ℂ} (cρ : ContinuousOn ρ (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ)) (out : ∀ κ s x, R ^ 2 ≤ far x → ρ (κ, s, x) = 0) :
    Adds Ψ (fun q => (front K l (q - q₀ s) : ℂ) * ((starRingEnd ℂ) (c s) * (Complex.exp (-(Complex.I * K * phase (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s))) * ρ (K⁻¹, s, q - q₀ s)))) (border K q₀ p M c A Ψ s l ρ) := by
  have cs : Continuous fun q : ι → ℝ => q - q₀ s := by fun_prop
  have cf : Continuous fun q : ι → ℝ => (front K l (q - q₀ s) : ℂ) := Complex.continuous_ofReal.comp ((front_cont K l).comp cs)
  have ch : Continuous fun q : ι → ℝ => ρ (K⁻¹, s, q - q₀ s) := cρ.comp_continuous (by fun_prop) fun q => ⟨⟨by positivity, inv_le_one_of_one_le₀ K1⟩, hs, trivial⟩
  have ce : Continuous fun q : ι → ℝ => Complex.exp (-(Complex.I * K * phase (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s))) := by unfold phase bend; fun_prop
  refine ⟨((cf.mul (continuous_const.mul (ce.mul ch))).smul cΨ).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (q₀ s) |R|) fun q hq => ?_), rfl⟩
  rw [out _ _ _ (ball_far R _ hq).le]
  simp

/-- What the slopes of the cut add to the packet, as it is on the way. -/
noncomputable def brims (L : Law ι W) (R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (z : ℝ × ℝ × (ι → ℝ)) : ℂ := brim L z.1 R (q₀ z.2.1 + z.2.2) (p z.2.1) (bar (M z.2.1)) z.2.2
/-- What the slope of the cut adds to the slope of a distance, as it is on the way. -/
noncomputable def laps (L : Law ι W) (R : ℝ) (q₀ : ℝ → ι → ℝ) (i : ι) (z : ℝ × ℝ × (ι → ℝ)) : ℂ := lap L R i (q₀ z.2.1 + z.2.2) z.2.2

attribute [local irreducible] brim in
theorem brims_cont {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T R : ℝ} {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} (k : Look T q₀ p M) : ContinuousOn (brims L R q₀ p M) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) := by
  have m : MapsTo (fun z : ℝ × ℝ × (ι → ℝ) => z.2.1) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) (Icc 0 T) := fun z hz => hz.2.1
  have d' : ContinuousOn (fun z : ℝ × ℝ × (ι → ℝ) => ((q₀ z.2.1, p z.2.1, bar (M z.2.1)) : Now ι)) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) := k.now.comp (by fun_prop) m
  have all : ContinuousOn (fun z : ℝ × ℝ × (ι → ℝ) => (z.1, q₀ z.2.1, p z.2.1, bar (M z.2.1), z.2.2)) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) :=
    continuousOn_fst.prodMk ((continuous_fst.comp_continuousOn d').prodMk ((continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn d')).prodMk ((continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn d')).prodMk (by fun_prop))))
  exact (brim_joint o R).comp_continuousOn all

omit [DecidableEq ι] in
theorem laps_cont {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T R : ℝ} {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} (k : Look T q₀ p M) (i : ι) : ContinuousOn (laps L R q₀ i) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) := by
  have h₁ := cut₁_cont R
  have m : MapsTo (fun z : ℝ × ℝ × (ι → ℝ) => z.2.1) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) (Icc 0 T) := fun z hz => hz.2.1
  have a : ContinuousOn (fun z : ℝ × ℝ × (ι → ℝ) => q₀ z.2.1 + z.2.2) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) := (k.place.comp (by fun_prop) m).add (by fun_prop)
  have g : ∀ j, ContinuousOn (fun z : ℝ × ℝ × (ι → ℝ) => (L.metric (q₀ z.2.1 + z.2.2) i j : ℂ)) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) := fun j => Complex.continuous_ofReal.comp_continuousOn ((o.metric i j).continuous.comp_continuousOn a)
  have x : ∀ j, ContinuousOn (fun z : ℝ × ℝ × (ι → ℝ) => (z.2.2 j : ℂ)) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) := fun j => by fun_prop
  have r : ContinuousOn (fun z : ℝ × ℝ × (ι → ℝ) => 4 * (cut₁ R (far z.2.2) : ℂ)) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) := by
    unfold far
    fun_prop
  unfold laps lap
  exact r.mul (continuousOn_finset_sum _ fun j _ => (g j).mul (x j))

theorem brims_zero (L : Law ι W) (R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (κ s : ℝ) {x : ι → ℝ} (z₁ : cut₁ R (far x) = 0) (z₂ : cut₂ R (far x) = 0) : brims L R q₀ p M (κ, s, x) = 0 := brim_zero L κ R _ _ _ z₁ z₂

omit [DecidableEq ι] in
theorem laps_zero (L : Law ι W) (R : ℝ) (q₀ : ℝ → ι → ℝ) (i : ι) (κ s : ℝ) {x : ι → ℝ} (z₁ : cut₁ R (far x) = 0) : laps L R q₀ i (κ, s, x) = 0 := by simp [laps, lap, z₁]

omit [DecidableEq ι] in
theorem drift_smooth {L : Law ι W} {n : ℕ} (o : L.Smooth n) (i : ι) : ContDiff ℝ (n + 3 : ℕ) (drift L i) := by
  unfold drift
  exact (ContDiff.sum fun j _ => (place_smooth (o.metric i j)).mul (pace_smooth j)).add (place_smooth (o.shift i))

/-- **What a state without time says about a motion, exactly.** Hamilton's function times the answer is a sum of other answers, and each of them has a factor that gets small for large `K`. -/
theorem told_front {L : Law ι W} {n : ℕ} (o : L.Smooth n) {K : ℝ} (K1 : 1 ≤ K) {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} (k : Look T q₀ p M) (c : ℝ → ℂ) (A : ℝ → ℝ) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) (so : Obeys L K (tube T R q₀) Ψ) {s : ℝ} (hs : s ∈ Icc 0 T) (l : List ι) :
    -((ham L (p s) (q₀ s) : ℂ) • beside K R q₀ p M c A Ψ s l) + (((-1 : ℂ) • thru K R q₀ p M c A Ψ s l (fun z => around L z - ham L (p s) (q₀ s)) + (-(Complex.I * (K : ℂ)⁻¹)) • thru K R q₀ p M c A Ψ s l (beneath L) + ((K : ℂ)⁻¹ ^ 2) • thru K R q₀ p M c A Ψ s l (fun z => (L.tail (z.1.1 + z.2) : ℂ)) + (K : ℂ)⁻¹ • border K q₀ p M c A Ψ s l (brims L R q₀ p M))
        + (√K : ℂ) • ∑ j : Fin l.length, ((-(2 * Complex.I * (K : ℂ)⁻¹)) • thru K R q₀ p M c A Ψ s (l.eraseIdx j) (drift L (l.get j)) + ((K : ℂ)⁻¹ ^ 2) • thru K R q₀ p M c A Ψ s (l.eraseIdx j) (fun z => (L.first (z.1.1 + z.2) (l.get j) : ℂ)) + ((K : ℂ)⁻¹ ^ 2) • border K q₀ p M c A Ψ s (l.eraseIdx j) (laps L R q₀ (l.get j)))
        + (K : ℂ)⁻¹ • ∑ j : Fin l.length, ∑ j' : Fin (l.eraseIdx j).length, thru K R q₀ p M c A Ψ s ((l.eraseIdx j).eraseIdx j') (fun z => (L.metric (z.1.1 + z.2) (l.get j) ((l.eraseIdx j).get j') : ℂ)))
      = (2 * (K : ℂ)⁻¹) • ∫ q, ((front K l (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • L.energy q (Ψ q) := by
  have K0 : 0 < K := by linarith
  have re : ∀ {f : (ι → ℝ) → ℝ}, Continuous f → Continuous fun z : Now ι × (ι → ℝ) => (f (z.1.1 + z.2) : ℂ) := fun cf => Complex.continuous_ofReal.comp (cf.comp (by fun_prop))
  have t := fun l {G : Now ι × (ι → ℝ) → ℂ} (cG : Continuous G) => thru_adds R0 K q₀ p M c A cΨ s l cG
  have b := fun l {ρ : ℝ × ℝ × (ι → ℝ) → ℂ} (cρ : ContinuousOn ρ (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ)) (out : ∀ κ s x, R ^ 2 ≤ far x → ρ (κ, s, x) = 0) => border_adds K1 q₀ p M c A cΨ hs l cρ out
  have h₀ := t l (G := fun _ => (1 : ℂ)) continuous_const
  have e₀ : thru K R q₀ p M c A Ψ s l (fun _ => (1 : ℂ)) = beside K R q₀ p M c A Ψ s l := by simp only [thru, one_smul, beside]
  rw [e₀] at h₀
  have h₁ := t l (G := fun z => around L z - ham L (p s) (q₀ s)) ((around_smooth o).continuous.sub continuous_const)
  have h₂ := t l (beneath_smooth o).continuous
  have h₃ := t l (G := fun z => (L.tail (z.1.1 + z.2) : ℂ)) (re o.tail.continuous)
  have h₄ := b l (brims_cont (R := R) o k) fun κ s x h => brims_zero L R q₀ p M κ s (cut_far R0 h).2.1 (cut_far R0 h).2.2
  have d₁ := fun j : Fin l.length => t (l.eraseIdx j) (drift_smooth o (l.get j)).continuous
  have d₂ := fun j : Fin l.length => t (l.eraseIdx j) (G := fun z => (L.first (z.1.1 + z.2) (l.get j) : ℂ)) (re (o.first (l.get j)).continuous)
  have d₃ := fun j : Fin l.length => b (l.eraseIdx j) (laps_cont (R := R) o k (l.get j)) fun κ s x h => laps_zero L R q₀ (l.get j) κ s (cut_far R0 h).2.1
  have g := fun (j : Fin l.length) (j' : Fin (l.eraseIdx j).length) => t ((l.eraseIdx j).eraseIdx j') (G := fun z => (L.metric (z.1.1 + z.2) (l.get j) ((l.eraseIdx j).get j') : ℂ)) (re (o.metric _ _).continuous)
  have all := (h₀.mul (-(ham L (p s) (q₀ s) : ℂ))).add ((((((h₁.mul (-1)).add (h₂.mul (-(Complex.I * (K : ℂ)⁻¹)))).add (h₃.mul ((K : ℂ)⁻¹ ^ 2))).add (h₄.mul (K : ℂ)⁻¹)).add
    ((Adds.sum fun j => (((d₁ j).mul (-(2 * Complex.I * (K : ℂ)⁻¹))).add ((d₂ j).mul ((K : ℂ)⁻¹ ^ 2))).add ((d₃ j).mul ((K : ℂ)⁻¹ ^ 2))).mul (√K : ℂ))).add ((Adds.sum fun j => Adds.sum fun j' => g j j').mul (K : ℂ)⁻¹))
  have te := times (wave_tests R0 K ((starRingEnd ℂ) (c s)) (A s) k hs) (φ := fun q => (front K l (q - q₀ s) : ℂ)) (φ₁ := fun i q => (front₁ K l i (q - q₀ s) : ℂ)) (φ₂ := fun i j q => (front₂ K l i j (q - q₀ s) : ℂ))
    (Complex.continuous_ofReal.comp ((front_cont K l).comp (by fun_prop))) (fun i => Complex.continuous_ofReal.comp ((front₁_cont K l i).comp (by fun_prop))) (fun i j => Complex.continuous_ofReal.comp ((front₂_cont K l i j).comp (by fun_prop)))
    (fun i => slope_from (front_slope K i l) (q₀ s)) (fun i j => slope_from (front_slope₂ K l i j) (q₀ s))
  have eq := so _ _ _ te
  rw [← neg_smul, ← all.2]
  have m : ∀ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) = wave K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) (q - q₀ s) := fun q => mirror K R q₀ p M c A s q
  simp only [m]
  rw [← eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  beta_reduce
  congr 1
  rw [turn_front o.even K0 R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) (q₀ s) l q]
  have back : q₀ s + (q - q₀ s) = q := add_sub_cancel _ _
  have bar' : (fun i j => (starRingEnd ℂ) (M s i j)) = bar (M s) := rfl
  simp only [around, beneath, drift, brims, laps, back, bar']
  obtain ⟨E, hE⟩ : ∃ E, E = Complex.exp (-(Complex.I * K * phase (A s) (p s) (bar (M s)) (q - q₀ s))) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = wave K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) (q - q₀ s) := ⟨_, rfl⟩
  rw [← hE, ← hw]
  have e₁ : ∑ j : Fin l.length, (-(2 * Complex.I * (K : ℂ)⁻¹) * ((front K (l.eraseIdx j) (q - q₀ s) : ℂ) * w * (∑ i, (L.metric q (l.get j) i : ℂ) * pace (p s) (bar (M s)) (q - q₀ s) i + L.shift q (l.get j))) + (K : ℂ)⁻¹ ^ 2 * ((front K (l.eraseIdx j) (q - q₀ s) : ℂ) * w * L.first q (l.get j)) + (K : ℂ)⁻¹ ^ 2 * ((front K (l.eraseIdx j) (q - q₀ s) : ℂ) * ((starRingEnd ℂ) (c s) * (E * lap L R (l.get j) q (q - q₀ s)))))
      = ∑ j : Fin l.length, (front K (l.eraseIdx j) (q - q₀ s) : ℂ) * (w * (-(2 * Complex.I * (K : ℂ)⁻¹) * (∑ i, (L.metric q (l.get j) i : ℂ) * pace (p s) (bar (M s)) (q - q₀ s) i + L.shift q (l.get j)) + (K : ℂ)⁻¹ ^ 2 * L.first q (l.get j)) + (starRingEnd ℂ) (c s) * (E * ((K : ℂ)⁻¹ ^ 2 * lap L R (l.get j) q (q - q₀ s)))) :=
    Finset.sum_congr rfl fun j _ => by ring
  have e₂ : ∑ j : Fin l.length, ∑ j' : Fin (l.eraseIdx j).length, (front K ((l.eraseIdx j).eraseIdx j') (q - q₀ s) : ℂ) * w * (L.metric q (l.get j) ((l.eraseIdx j).get j') : ℂ)
      = ∑ j : Fin l.length, ∑ j' : Fin (l.eraseIdx j).length, (front K ((l.eraseIdx j).eraseIdx j') (q - q₀ s) : ℂ) * (L.metric q (l.get j) ((l.eraseIdx j).get j') * w) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  rw [e₁, e₂]
  ring

omit [DecidableEq ι] in
/-- What the slopes of the cut add is not larger than the weight of the rest, at every order. -/
theorem level_rim (m n : ℕ) {T R : ℝ} (R0 : 0 < R) {ρ : ℝ × ℝ × (ι → ℝ) → ℂ} (cρ : ContinuousOn ρ (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ)) (near : ∀ κ s x, far x ≤ R ^ 2 / 2 → ρ (κ, s, x) = 0) (out : ∀ κ s x, R ^ 2 ≤ far x → ρ (κ, s, x) = 0)
    {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} (k : Look T q₀ p M) (c : ℝ → ℂ) (A : ℝ → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → ‖border K q₀ p M c A Ψ s l ρ‖ ≤ C * (B + weight K R q₀ M c Ψ s / √K ^ n) := by
  obtain ⟨C, C0, h⟩ := beside_rim (W := W) m n R0 cρ near out (q₀ := q₀) (p := p) (c := c) (A := A) k.held
  refine ⟨C, C0, fun K K1 Ψ cΨ s hs l hl B B0 => (h K K1 Ψ cΨ s hs l hl).trans ?_⟩
  rw [mul_add, div_mul_eq_mul_div, mul_div_assoc]
  exact le_add_of_nonneg_left (by positivity)

/-- The bound for the parts in which one distance is gone. -/
theorem one_gone {K F d₁ d₂ d₃ : ℝ} (K1 : 1 ≤ K) {x y z : W} (h₁ : ‖x‖ ≤ d₁ * F) (h₂ : ‖y‖ ≤ d₂ * F) (h₃ : ‖z‖ ≤ d₃ * F) :
    ‖(-(2 * Complex.I * (K : ℂ)⁻¹)) • x + ((K : ℂ)⁻¹ ^ 2) • y + ((K : ℂ)⁻¹ ^ 2) • z‖ ≤ K⁻¹ * ((2 * d₁ + d₂ + d₃) * F) := by
  have K0 : 0 < K := by linarith
  have n₁ : ‖-(2 * Complex.I * (K : ℂ)⁻¹)‖ = 2 * K⁻¹ := by rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, norm_inv, Complex.norm_real, Real.norm_of_nonneg K0.le]; norm_num
  have n₂ : ‖((K : ℂ)⁻¹ ^ 2)‖ = K⁻¹ ^ 2 := by rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg K0.le]
  have i0 : 0 ≤ K⁻¹ := by positivity
  have i1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ K1
  have sq : K⁻¹ ^ 2 ≤ K⁻¹ := by nlinarith
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_smul, norm_smul, n₁, n₂]
  have e₁ : 2 * K⁻¹ * ‖x‖ ≤ 2 * K⁻¹ * (d₁ * F) := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have e₂ : K⁻¹ ^ 2 * ‖y‖ ≤ K⁻¹ * (d₂ * F) := mul_le_mul sq h₂ (norm_nonneg _) i0
  have e₃ : K⁻¹ ^ 2 * ‖z‖ ≤ K⁻¹ * (d₃ * F) := mul_le_mul sq h₃ (norm_nonneg _) i0
  calc _ ≤ 2 * K⁻¹ * (d₁ * F) + K⁻¹ * (d₂ * F) + K⁻¹ * (d₃ * F) := by linarith
    _ = _ := by ring

/-- All the bounds together. -/
theorem gathered {K F C₁ C₂ C₃ C₄ C₅ D G : ℝ} (K1 : 1 ≤ K) {h : ℂ} {b x₁ x₂ x₃ x₄ x₅ y z : W}
    (e : -(h • b) + (((-1 : ℂ) • x₁ + (-(Complex.I * (K : ℂ)⁻¹)) • x₂ + ((K : ℂ)⁻¹ ^ 2) • x₃ + (K : ℂ)⁻¹ • x₄) + (√K : ℂ) • y + (K : ℂ)⁻¹ • z) = (2 * (K : ℂ)⁻¹) • x₅)
    (h₁ : ‖x₁‖ ≤ C₁ / √K * F) (h₂ : ‖x₂‖ ≤ C₂ * F) (h₃ : ‖x₃‖ ≤ C₃ * F) (h₄ : ‖x₄‖ ≤ C₄ * F) (h₅ : ‖x₅‖ ≤ C₅ * F) (hy : ‖y‖ ≤ K⁻¹ * (D * F)) (hz : ‖z‖ ≤ G * F) :
    ‖h‖ * ‖b‖ ≤ (C₁ + C₂ + C₃ + C₄ + 2 * C₅ + D + G) / √K * F := by
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  have r1 : 1 ≤ √K := Real.one_le_sqrt.mpr K1
  have e' : h • b = ((-1 : ℂ) • x₁ + (-(Complex.I * (K : ℂ)⁻¹)) • x₂ + ((K : ℂ)⁻¹ ^ 2) • x₃ + (K : ℂ)⁻¹ • x₄) + (√K : ℂ) • y + (K : ℂ)⁻¹ • z - (2 * (K : ℂ)⁻¹) • x₅ := by
    rw [← e]
    abel
  have nK : ‖(K : ℂ)⁻¹‖ = K⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg K0.le]
  have n₂ : ‖-(Complex.I * (K : ℂ)⁻¹)‖ = K⁻¹ := by rw [norm_neg, norm_mul, Complex.norm_I, nK, one_mul]
  have n₃ : ‖((K : ℂ)⁻¹ ^ 2)‖ = K⁻¹ ^ 2 := by rw [norm_pow, nK]
  have n₄ : ‖(√K : ℂ)‖ = √K := by rw [Complex.norm_real, Real.norm_of_nonneg rK.le]
  have n₅ : ‖(2 * (K : ℂ)⁻¹)‖ = 2 * K⁻¹ := by rw [norm_mul, nK]; norm_num
  have i0 : 0 ≤ K⁻¹ := by positivity
  have ir : K⁻¹ = (√K)⁻¹ * (√K)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt K0.le]
  have j0 : 0 ≤ (√K)⁻¹ := by positivity
  have j1 : (√K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ r1
  have i1 : K⁻¹ ≤ (√K)⁻¹ := by rw [ir]; nlinarith
  have i2 : K⁻¹ ^ 2 ≤ (√K)⁻¹ := by nlinarith
  have tri : ‖h • b‖ ≤ ‖(-1 : ℂ) • x₁‖ + ‖(-(Complex.I * (K : ℂ)⁻¹)) • x₂‖ + ‖((K : ℂ)⁻¹ ^ 2) • x₃‖ + ‖(K : ℂ)⁻¹ • x₄‖ + ‖(√K : ℂ) • y‖ + ‖(K : ℂ)⁻¹ • z‖ + ‖(2 * (K : ℂ)⁻¹) • x₅‖ := by
    rw [e']
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ le_rfl)) le_rfl)) le_rfl)
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  rw [norm_smul, norm_smul, norm_smul, norm_smul, norm_smul, norm_smul, norm_smul, norm_smul, nK, n₂, n₃, n₄, n₅, norm_neg, norm_one, one_mul] at tri
  have f₂ : K⁻¹ * ‖x₂‖ ≤ (√K)⁻¹ * (C₂ * F) := mul_le_mul i1 h₂ (norm_nonneg _) j0
  have f₃ : K⁻¹ ^ 2 * ‖x₃‖ ≤ (√K)⁻¹ * (C₃ * F) := mul_le_mul i2 h₃ (norm_nonneg _) j0
  have f₄ : K⁻¹ * ‖x₄‖ ≤ (√K)⁻¹ * (C₄ * F) := mul_le_mul i1 h₄ (norm_nonneg _) j0
  have f₅ : 2 * K⁻¹ * ‖x₅‖ ≤ 2 * (√K)⁻¹ * (C₅ * F) := mul_le_mul (by linarith) h₅ (norm_nonneg _) (by positivity)
  have fz : K⁻¹ * ‖z‖ ≤ (√K)⁻¹ * (G * F) := mul_le_mul i1 hz (norm_nonneg _) j0
  have fy : √K * ‖y‖ ≤ (√K)⁻¹ * (D * F) := by
    refine (mul_le_mul_of_nonneg_left hy rK.le).trans_eq ?_
    rw [ir]
    field_simp
  have f₁ : ‖x₁‖ ≤ (√K)⁻¹ * (C₁ * F) := h₁.trans_eq (by rw [div_eq_mul_inv]; ring)
  refine tri.trans ?_
  calc _ ≤ (√K)⁻¹ * (C₁ * F) + (√K)⁻¹ * (C₂ * F) + (√K)⁻¹ * (C₃ * F) + (√K)⁻¹ * (C₄ * F) + (√K)⁻¹ * (D * F) + (√K)⁻¹ * (G * F) + 2 * (√K)⁻¹ * (C₅ * F) := by linarith
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- **One factor.** Hamilton's function times an answer is at most `C / √K` times the neighbours. -/
theorem one_factor [CompleteSpace W] (m : ℕ) {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} (k : Look T q₀ p M) (c : ℝ → ℂ) (A : ℝ → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → Obeys L K (tube T R q₀) Ψ → ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m → ∀ B, 0 ≤ B → (∀ l' : List ι, l'.length ≤ n + m → ‖beside K R q₀ p M c A Ψ s l'‖ ≤ B) →
      |ham L (p s) (q₀ s)| * ‖beside K R q₀ p M c A Ψ s l‖ ≤ C / √K * (B + weight K R q₀ M c Ψ s / √K ^ n) := by
  have le : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ ((n + 3 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : n + 1 ≤ n + 3)
  obtain ⟨C₁, C₁0, h₁⟩ := level_one (W := W) m o R0 k c A
  obtain ⟨C₂, C₂0, h₂⟩ := level (W := W) m (beneath_smooth o) R0 k c A
  obtain ⟨C₃, C₃0, h₃⟩ := level (W := W) m (place_smooth o.tail) R0 k c A
  obtain ⟨C₄, C₄0, h₄⟩ := level_rim (W := W) m n R0 (brims_cont (R := R) o k) (fun κ s x h => brims_zero L R q₀ p M κ s (cut_near R0 h).2.1 (cut_near R0 h).2.2) (fun κ s x h => brims_zero L R q₀ p M κ s (cut_far R0 h).2.1 (cut_far R0 h).2.2) k c A
  obtain ⟨C₅, C₅0, h₅⟩ := level_energy m o.energy R0 k c A
  choose D₁ D₁0 d₁ using fun i => level (W := W) (m - 1) ((drift_smooth o i).of_le le) R0 k c A
  choose D₂ D₂0 d₂ using fun i => level (W := W) (m - 1) (place_smooth (o.first i)) R0 k c A
  choose D₃ D₃0 d₃ using fun i => level_rim (W := W) (m - 1) n R0 (laps_cont (R := R) o k i) (fun κ s x h => laps_zero L R q₀ i κ s (cut_near R0 h).2.1) (fun κ s x h => laps_zero L R q₀ i κ s (cut_far R0 h).2.1) k c A
  choose G G0 g using fun i j => level (W := W) (m - 1 - 1) (place_smooth ((o.metric i j).of_le le)) R0 k c A
  have D0 : ∀ i, 0 ≤ 2 * D₁ i + D₂ i + D₃ i := fun i => by linarith [D₁0 i, D₂0 i, D₃0 i]
  refine ⟨C₁ + C₂ + C₃ + C₄ + 2 * C₅ + m * (∑ i, (2 * D₁ i + D₂ i + D₃ i)) + m * (m * ∑ i, ∑ j, G i j), ?_, fun K K1 Ψ cΨ so s hs l hl B B0 hB => ?_⟩
  · have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => D0 i
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => G0 i j
    positivity
  have w0 := weight_nonneg K R q₀ M c Ψ s
  have F0 : 0 ≤ B + weight K R q₀ M c Ψ s / √K ^ n := by positivity
  have less : ∀ j : Fin l.length, (l.eraseIdx j).length = m - 1 := fun j => by rw [List.length_eraseIdx_of_lt j.2, hl]
  have less' : ∀ (j : Fin l.length) (j' : Fin (l.eraseIdx j).length), ((l.eraseIdx j).eraseIdx j').length = m - 1 - 1 := fun j j' => by rw [List.length_eraseIdx_of_lt j'.2, less]
  have e := told_front o K1 R0 k c A cΨ so hs l
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  refine gathered K1 e (h₁ K K1 Ψ cΨ s hs l hl B B0 hB) (h₂ K K1 Ψ cΨ s hs l hl B B0 hB) (h₃ K K1 Ψ cΨ s hs l hl B B0 hB) (h₄ K K1 Ψ cΨ s hs l hl B B0) (h₅ K K1 Ψ cΨ s hs l hl B B0 hB) ?_ ?_
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => one_gone K1 (d₁ (l.get j) K K1 Ψ cΨ s hs _ (less j) B B0 fun l' hl' => hB l' (by omega)) (d₂ (l.get j) K K1 Ψ cΨ s hs _ (less j) B B0 fun l' hl' => hB l' (by omega)) (d₃ (l.get j) K K1 Ψ cΨ s hs _ (less j) B B0)).trans ?_)
    have all : ∀ j : Fin l.length, K⁻¹ * ((2 * D₁ (l.get j) + D₂ (l.get j) + D₃ (l.get j)) * (B + weight K R q₀ M c Ψ s / √K ^ n)) ≤ K⁻¹ * ((∑ i, (2 * D₁ i + D₂ i + D₃ i)) * (B + weight K R q₀ M c Ψ s / √K ^ n)) := fun j =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => 2 * D₁ i + D₂ i + D₃ i) (fun i _ => D0 i) (Finset.mem_univ _)) F0) (by positivity)
    refine (Finset.sum_le_sum fun j _ => all j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hl, nsmul_eq_mul]
    ring
  · have all : ∀ (j : Fin l.length) (j' : Fin (l.eraseIdx j).length), ‖thru K R q₀ p M c A Ψ s ((l.eraseIdx j).eraseIdx j') (fun z => (L.metric (z.1.1 + z.2) (l.get j) ((l.eraseIdx j).get j') : ℂ))‖ ≤ (∑ i, ∑ j, G i j) * (B + weight K R q₀ M c Ψ s / √K ^ n) := fun j j' => by
      refine (g _ _ K K1 Ψ cΨ s hs _ (less' j j') B B0 fun l' hl' => hB l' (by omega)).trans (mul_le_mul_of_nonneg_right ?_ F0)
      exact (Finset.single_le_sum (f := fun i' => G (l.get j) i') (fun i _ => G0 _ i) (Finset.mem_univ _)).trans (Finset.single_le_sum (f := fun i => ∑ j, G i j) (fun i _ => Finset.sum_nonneg fun j _ => G0 i j) (Finset.mem_univ _))
    have S0 : 0 ≤ (∑ i, ∑ j, G i j) * (B + weight K R q₀ M c Ψ s / √K ^ n) := mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => G0 i j) F0
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j' _ => all j j')).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, less, hl]
    have m1 : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    calc _ ≤ (m : ℝ) * ((m : ℝ) * ((∑ i, ∑ j, G i j) * (B + weight K R q₀ M c Ψ s / √K ^ n))) := by gcongr
      _ = _ := by ring

/-- **Only the histories that relativity allows, at every order.** `E` is the value of Hamilton's function for the place and the momentum that one asks for. `E ^ j` times the answer, and times each neighbour of the answer, is at most `C / √K ^ j` times the weight of the state near the place. This holds for every power `j` up to `n + 1`. -/
theorem any_true_all [CompleteSpace W] {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} (k : Look T q₀ p M) (c : ℝ → ℂ) (A : ℝ → ℝ) : ∀ j, j ≤ n + 1 → ∀ m,
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → Obeys L K (tube T R q₀) Ψ → ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length = m →
      |ham L (p s) (q₀ s)| ^ j * ‖beside K R q₀ p M c A Ψ s l‖ ≤ C / √K ^ j * weight K R q₀ M c Ψ s
  | 0 => fun _ m => by
    obtain ⟨C, C0, h⟩ := beside_le (W := W) m R0 (q₀ := q₀) (p := p) (c := c) (A := A) k.held
    exact ⟨C, C0, fun K K1 Ψ cΨ _ s hs l hl => by rw [pow_zero, pow_zero, one_mul, div_one]; exact h K K1 Ψ cΨ s hs l hl⟩
  | j + 1 => fun hj m => by
    obtain ⟨C, C0, h⟩ := one_factor (W := W) m o R0 k c A
    choose D D0 d using any_true_all o R0 k c A j (by omega)
    obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn ((ham_both o).continuous.comp_continuousOn (k.push.prodMk k.place))
    have E0 : 0 ≤ ∑ i ∈ Finset.range (n + m + 1), D i := Finset.sum_nonneg fun i _ => D0 i
    refine ⟨C * (∑ i ∈ Finset.range (n + m + 1), D i + |H| ^ j), by positivity, fun K K1 Ψ cΨ so s hs l hl => ?_⟩
    have K0 : 0 < K := by linarith
    have rK := Real.sqrt_pos.mpr K0
    have r1 : 1 ≤ √K := Real.one_le_sqrt.mpr K1
    have w0 := weight_nonneg K R q₀ M c Ψ s
    have small : |ham L (p s) (q₀ s)| ≤ |H| := (hH s hs).trans (le_abs_self H)
    rcases eq_or_ne (ham L (p s) (q₀ s)) 0 with z | z
    · rw [z, abs_zero, zero_pow (by omega), zero_mul]
      positivity
    have a0 : 0 < |ham L (p s) (q₀ s)| := abs_pos.mpr z
    obtain ⟨a, ha⟩ : ∃ a, a = |ham L (p s) (q₀ s)| := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = weight K R q₀ M c Ψ s := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E, E = ∑ i ∈ Finset.range (n + m + 1), D i := ⟨_, rfl⟩
    have e := h K K1 Ψ cΨ so s hs l hl (E / √K ^ j * w / a ^ j) (by rw [hE, hw, ha]; positivity) fun l' hl' => by
      rw [le_div_iff₀ (by rw [ha]; positivity), mul_comm, ha, hw]
      refine (d l'.length K K1 Ψ cΨ so s hs l' rfl).trans ?_
      have : D l'.length ≤ E := by rw [hE]; exact Finset.single_le_sum (f := D) (fun i _ => D0 i) (Finset.mem_range.mpr (by omega))
      gcongr
    rw [← ha, ← hw] at e
    rw [← ha] at a0 small
    rw [← hw] at w0
    rw [← ha, ← hw, ← hE, pow_succ, mul_assoc]
    have p1 : w / √K ^ n ≤ w / √K ^ j := div_le_div_of_nonneg_left w0 (by positivity) (pow_le_pow_right₀ r1 (by omega))
    have p2 : a ^ j ≤ |H| ^ j := pow_le_pow_left₀ a0.le small j
    calc _ ≤ a ^ j * (C / √K * (E / √K ^ j * w / a ^ j + w / √K ^ n)) := mul_le_mul_of_nonneg_left e (by positivity)
      _ = C / √K * (E / √K ^ j * w) + C / √K * (a ^ j * (w / √K ^ n)) := by field_simp
      _ ≤ C / √K * (E / √K ^ j * w) + C / √K * (|H| ^ j * (w / √K ^ j)) := by gcongr
      _ = _ := by rw [pow_succ]; field_simp

/-- **A state without time contains only the histories that relativity allows.** Ask it about a place and a momentum for which Hamilton's function is `E`. If `E` is not zero, the size of the answer is at most `C / (|E| √K) ^ (n + 1)` times the weight of the state near the place. `n` is as large as the smoothness of the equation allows. -/
theorem any_true [CompleteSpace W] {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} (k : Look T q₀ p M) (c : ℝ → ℂ) (A : ℝ → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → Obeys L K (tube T R q₀) Ψ → ∀ s ∈ Icc 0 T, ham L (p s) (q₀ s) ≠ 0 →
      ‖told K R q₀ p M c A Ψ s‖ ≤ C / (|ham L (p s) (q₀ s)| * √K) ^ (n + 1) * weight K R q₀ M c Ψ s := by
  obtain ⟨C, C0, h⟩ := any_true_all (W := W) o R0 k c A (n + 1) le_rfl 0
  refine ⟨C, C0, fun K K1 Ψ cΨ so s hs z => ?_⟩
  have e := h K K1 Ψ cΨ so s hs [] rfl
  have a0 : 0 < |ham L (p s) (q₀ s)| := abs_pos.mpr z
  have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
  rw [beside_nil] at e
  rw [mul_pow]
  calc _ = (|ham L (p s) (q₀ s)| ^ (n + 1) * ‖told K R q₀ p M c A Ψ s‖) / |ham L (p s) (q₀ s)| ^ (n + 1) := by field_simp
    _ ≤ (C / √K ^ (n + 1) * weight K R q₀ M c Ψ s) / |ham L (p s) (q₀ s)| ^ (n + 1) := by gcongr
    _ = _ := by field_simp

#print axioms Look.of
#print axioms bar_cont
#print axioms Look.now
#print axioms Look.path
#print axioms wave_tests
#print axioms around_one
#print axioms level
#print axioms level_energy
#print axioms level_one
#print axioms Adds.add
#print axioms Adds.mul
#print axioms Adds.sum
#print axioms thru_adds
#print axioms border_adds
#print axioms brims_cont
#print axioms laps_cont
#print axioms brims_zero
#print axioms laps_zero
#print axioms drift_smooth
#print axioms told_front
#print axioms level_rim
#print axioms one_gone
#print axioms gathered
#print axioms one_factor
#print axioms any_true_all
#print axioms any_true
end Anytrue
