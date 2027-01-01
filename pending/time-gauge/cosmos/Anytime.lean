import Anyevolution

/- **Every state, every history, for any metric on the space of the heavy variables.**

`Everyhistory` has a flat space of heavy variables. Relativity does not: its metric on this space depends on the variables, and there is a shift and a free choice of the lapse. Here all this is allowed (`Anylaw.Law`). The state only has to be continuous and to obey the equation without time near the history.

**What is proved** (`any_time`). Take any such state, and any history of the heavy variables that obeys Hamilton's equations. What the state says about the content along this history follows Schrödinger's equation, with the energy that the content has on this history. The error is `C / √K` times the answer and its neighbours, and a part that falls with any power of `1 / √K` for the rest of the state. `C` does not depend on the state or on `K`.

The order of the factors in the equation changes only a number in the packet, and not what the content does.

What this does not show. The theorem does not choose a history. The bound is an absolute one: it says something only if the answer is not much smaller than its neighbours (`Anygoes.any_time_part`). The energy of the content is a bounded operator, and the number of heavy variables is finite. The theorem is about one equation. In relativity there is one for each place, and a state has to obey them all: see `Anylapse` and `Wholestory`. -/
namespace Anytime
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution

variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- How a complex number acts on the content. -/
noncomputable def scale (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] : ℂ →L[ℝ] W →L[ℂ] W := (ContinuousLinearMap.toSpanSingleton ℂ (ContinuousLinearMap.id ℂ W)).restrictScalars ℝ

theorem scale_apply (z : ℂ) (x : W) : scale W z x = z • x := by
  show (ContinuousLinearMap.toSpanSingleton ℂ (ContinuousLinearMap.id ℂ W) z) x = z • x
  rw [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]

/-- What the history is doing at the moment `s`, at no distance from it. -/
noncomputable def here (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (s : ℝ) : Now ι × (ι → ℝ) := ((q₀ s, p s, bar (M s)), 0)
/-- A step away from the history. -/
noncomputable def away (ι : Type*) [Fintype ι] : (ι → ℝ) →L[ℝ] Now ι × (ι → ℝ) := ContinuousLinearMap.inr ℝ (Now ι) (ι → ℝ)

theorem here_away (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (s : ℝ) (x : ι → ℝ) : here q₀ p M s + away ι x = ((q₀ s, p s, bar (M s)), x) := by
  simp [here, away]

section
variable [DecidableEq ι]

/-- What the slopes of the cut add to what the packet does not follow. -/
noncomputable def hem (L : Law ι W) (R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (z : ℝ × ℝ × (ι → ℝ)) : ℂ :=
  -(2 * (cut₁ R (far z.2.2) : ℂ) * ∑ i, (z.2.2 i : ℂ) * (speed L (p z.2.1) (q₀ z.2.1) i : ℂ)) + Complex.I / 2 * brim L z.1 R (q₀ z.2.1 + z.2.2) (p z.2.1) (bar (M z.2.1)) z.2.2

/-- The cut and its slopes against everything else in the equation, as something continuous in all that goes into it. -/
theorem brim_joint {L : Law ι W} {n : ℕ} (o : L.Smooth n) (R : ℝ) : Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ι → ℂ) × (ι → ℝ) => brim L z.1 R (z.2.1 + z.2.2.2.2) z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  have cf : Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ι → ℂ) × (ι → ℝ) => far z.2.2.2.2 := by unfold far; fun_prop
  have β₁ : Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ι → ℂ) × (ι → ℝ) => (cut₁ R (far z.2.2.2.2) : ℂ) := Complex.continuous_ofReal.comp ((cut₁_cont R).comp cf)
  have β₂ : Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ι → ℂ) × (ι → ℝ) => (cut₂ R (far z.2.2.2.2) : ℂ) := Complex.continuous_ofReal.comp ((cut₂_cont R).comp cf)
  have x : ∀ i, Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ι → ℂ) × (ι → ℝ) => (z.2.2.2.2 i : ℂ) := fun i => by fun_prop
  have k : Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ι → ℂ) × (ι → ℝ) => (z.1 : ℂ) := by fun_prop
  have u : ∀ i, Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ι → ℂ) × (ι → ℝ) => pace z.2.2.1 z.2.2.2.1 z.2.2.2.2 i := fun i => by unfold pace bend; fun_prop
  have at' : Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ι → ℂ) × (ι → ℝ) => z.2.1 + z.2.2.2.2 := by fun_prop
  have G : ∀ i j, Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ι → ℂ) × (ι → ℝ) => (L.metric (z.2.1 + z.2.2.2.2) i j : ℂ) := fun i j => Complex.continuous_ofReal.comp ((o.metric i j).continuous.comp at')
  have b : ∀ i, Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ι → ℂ) × (ι → ℝ) => (L.shift (z.2.1 + z.2.2.2.2) i : ℂ) := fun i => Complex.continuous_ofReal.comp ((o.shift i).continuous.comp at')
  have f : ∀ i, Continuous fun z : ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ι → ℂ) × (ι → ℝ) => (L.first (z.2.1 + z.2.2.2.2) i : ℂ) := fun i => Complex.continuous_ofReal.comp ((o.first i).continuous.comp at')
  have t₁ := (continuous_const (y := -(2 * Complex.I))).mul β₁ |>.mul (continuous_finset_sum Finset.univ fun i _ => continuous_finset_sum Finset.univ fun j _ => (G i j).mul (((u i).mul (x j)).add ((u j).mul (x i))))
  have t₂ := (continuous_const (y := 4 * Complex.I)).mul β₁ |>.mul (continuous_finset_sum Finset.univ fun i _ => (b i).mul (x i))
  have t₃ := continuous_finset_sum Finset.univ fun i _ => continuous_finset_sum Finset.univ fun j _ => (G i j).mul (((((continuous_const (y := (4 : ℂ))).mul β₂).mul (x i)).mul (x j)).add (((continuous_const (y := (2 : ℂ))).mul β₁).mul (continuous_const (y := ((along j i : ℝ) : ℂ)))))
  have t₄ := (continuous_const (y := (2 : ℂ))).mul β₁ |>.mul (continuous_finset_sum Finset.univ fun i _ => (f i).mul (x i))
  exact (t₁.sub t₂).add (k.mul (t₃.add t₄))

attribute [local irreducible] brim in
/-- The same along a history. -/
theorem brim_cont {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T R : ℝ} {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) :
    ContinuousOn (fun z : ℝ × ℝ × (ι → ℝ) => brim L z.1 R (q₀ z.2.1 + z.2.2) (p z.2.1) (bar (M z.2.1)) z.2.2) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) := by
  obtain ⟨d, -, -⟩ := doing y g
  have m : MapsTo (fun z : ℝ × ℝ × (ι → ℝ) => z.2.1) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) (Icc 0 T) := fun z hz => hz.2.1
  have d' : ContinuousOn (fun z : ℝ × ℝ × (ι → ℝ) => ((q₀ z.2.1, p z.2.1, bar (M z.2.1)) : Now ι)) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) := d.comp (by fun_prop) m
  have all : ContinuousOn (fun z : ℝ × ℝ × (ι → ℝ) => (z.1, q₀ z.2.1, p z.2.1, bar (M z.2.1), z.2.2)) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) :=
    continuousOn_fst.prodMk ((continuous_fst.comp_continuousOn d').prodMk ((continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn d')).prodMk ((continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn d')).prodMk (by fun_prop))))
  exact (brim_joint o R).comp_continuousOn all

theorem hem_cont {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T R : ℝ} {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) :
    ContinuousOn (hem L R q₀ p M) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) := by
  have h₁ := cut₁_cont R
  have m : MapsTo (fun z : ℝ × ℝ × (ι → ℝ) => z.2.1) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) (Icc 0 T) := fun z hz => hz.2.1
  have s : ∀ i, ContinuousOn (fun s => speed L (p s) (q₀ s) i) (Icc 0 T) := fun i => ((slopes_cont o).2.1 i).comp_continuousOn (y.cont.prodMk y.cont_p)
  have s' : ∀ i, ContinuousOn (fun z : ℝ × ℝ × (ι → ℝ) => (speed L (p z.2.1) (q₀ z.2.1) i : ℂ)) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) := fun i => Complex.continuous_ofReal.comp_continuousOn ((s i).comp (by fun_prop) m)
  have r : ContinuousOn (fun z : ℝ × ℝ × (ι → ℝ) => 2 * (cut₁ R (far z.2.2) : ℂ)) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) := by
    unfold far
    fun_prop
  have x : ∀ i, ContinuousOn (fun z : ℝ × ℝ × (ι → ℝ) => (z.2.2 i : ℂ)) (Icc 0 1 ×ˢ Icc 0 T ×ˢ univ) := fun i => by fun_prop
  exact ((r.mul (continuousOn_finset_sum _ fun i _ => (x i).mul (s' i))).neg).add (continuousOn_const.mul (brim_cont o y g))

theorem brim_zero (L : Law ι W) (κ R : ℝ) (q p : ι → ℝ) (N : ι → ι → ℂ) {x : ι → ℝ} (z₁ : cut₁ R (far x) = 0) (z₂ : cut₂ R (far x) = 0) : brim L κ R q p N x = 0 := by
  simp [brim, z₁, z₂]

theorem hem_zero (L : Law ι W) (R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (κ s : ℝ) {x : ι → ℝ} (z₁ : cut₁ R (far x) = 0) (z₂ : cut₂ R (far x) = 0) : hem L R q₀ p M (κ, s, x) = 0 := by
  simp [hem, brim_zero L κ R _ _ _ z₁ z₂, z₁]

omit [DecidableEq ι] in
/-- The value of the terms of the next order at the history. -/
theorem beneath_one (L : Law ι W) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (s : ℝ) (x : Now ι × (ι → ℝ)) : given (beneath L) (here q₀ p M s) 1 x = trace L (q₀ s) (fun i => (p s i : ℂ)) (bar (M s)) := by
  rw [given, Finset.sum_range_one, iteratedFDeriv_zero_apply]
  have : pace (p s) (bar (M s)) 0 = fun i => (p s i : ℂ) := funext fun i => by simp [pace, bend]
  simp [here, beneath, this]

/-- **What the packet does not follow.** Only Hamilton's function beyond its bend is left, the terms of the next order beyond their value, one term with `K⁻¹`, and what the cut adds. -/
theorem rest_parts {L : Law ι W} {n : ℕ} (o : L.Smooth n) {K : ℝ} (K0 : K ≠ 0) (R : ℝ) {T : ℝ} {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) (s : ℝ) (q : ι → ℝ) :
    moves' L K R q₀ p M c A s q + Complex.I * K / 2 * turn L K (fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q)) (fun i => packet₁ K R q₀ p M c A i s) (fun i j => packetₘ K R q₀ p M c A i j s) q
      = (starRingEnd ℂ) (packet K R q₀ p M c A s q) * (-(Complex.I * K / 2) * (around L (here q₀ p M s + away ι (q - q₀ s)) - given (around L) (here q₀ p M s) 3 (away ι (q - q₀ s)))
          + 1 / 2 * (beneath L (here q₀ p M s + away ι (q - q₀ s)) - given (beneath L) (here q₀ p M s) 1 (away ι (q - q₀ s))) + Complex.I * (K : ℂ)⁻¹ / 2 * L.tail q)
        + (starRingEnd ℂ) (c s) * (Complex.exp (-(Complex.I * K * phase (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s))) * hem L R q₀ p M (K⁻¹, s, q - q₀ s)) := by
  have K1 : (K : ℂ) ≠ 0 := by exact_mod_cast K0
  have even : ∀ i j, bar (M s) i j = bar (M s) j i := fun i j => congrArg (starRingEnd ℂ) (g.even s i j)
  have tw := turn_wave L K0 R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) (q₀ s) q
  have same : (fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q)) = fun q => wave K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) (q - q₀ s) := funext fun q => mirror K R q₀ p M c A s q
  have t := turns_is L (p s) (q₀ s) even (q - q₀ s)
  have th : given (around L) (here q₀ p M s) 3 (away ι (q - q₀ s)) = three L (p s) (q₀ s) (bar (M s)) (q - q₀ s) := around_three o (q₀ s) (p s) (bar (M s)) (q - q₀ s)
  have back : q₀ s + (q - q₀ s) = q := add_sub_cancel _ _
  have bar' : (fun i j => (starRingEnd ℂ) (M s i j)) = bar (M s) := rfl
  rw [beneath_one, th, here_away, around, beneath, mirror, bar']
  show moves' L K R q₀ p M c A s q + Complex.I * K / 2 * turn L K (fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q)) (fun i q => wave₁ K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) i (q - q₀ s)) (fun i j q => mixed K R ((starRingEnd ℂ) (c s)) (A s) (p s) (bar (M s)) i j (q - q₀ s)) q = _
  rw [same, tw, moves', wave', t, hem]
  dsimp only
  rw [back, wave]
  obtain ⟨E, hE⟩ : ∃ E, E = Complex.exp (-(Complex.I * K * phase (A s) (p s) (bar (M s)) (q - q₀ s))) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = brim L K⁻¹ R q (p s) (bar (M s)) (q - q₀ s) := ⟨_, rfl⟩
  obtain ⟨a₀, h₀⟩ : ∃ a, a = trace L (q₀ s) (fun i => (p s i : ℂ)) (bar (M s)) := ⟨_, rfl⟩
  obtain ⟨a₁, h₁⟩ : ∃ a, a = trace L q (pace (p s) (bar (M s)) (q - q₀ s)) (bar (M s)) := ⟨_, rfl⟩
  obtain ⟨a₂, h₂⟩ : ∃ a, a = symbol L q (pace (p s) (bar (M s)) (q - q₀ s)) := ⟨_, rfl⟩
  obtain ⟨a₃, h₃⟩ : ∃ a, a = three L (p s) (q₀ s) (bar (M s)) (q - q₀ s) := ⟨_, rfl⟩
  have v : ((cut₁ R (far (q - q₀ s)) * (-(2 * ∑ i, (q - q₀ s) i * speed L (p s) (q₀ s) i)) : ℝ) : ℂ) = -(2 * (cut₁ R (far (q - q₀ s)) : ℂ) * ∑ i, ((q - q₀ s) i : ℂ) * (speed L (p s) (q₀ s) i : ℂ)) := by
    push_cast
    ring
  rw [← hE, ← hb, ← h₀, ← h₁, ← h₂, ← h₃, v]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = (K : ℂ)⁻¹ := ⟨_, rfl⟩
  have Kκ : (K : ℂ) * κ = 1 := by rw [hκ, mul_inv_cancel₀ K1]
  rw [← hκ]
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, β = (cut R (far (q - q₀ s)) : ℂ) := ⟨_, rfl⟩
  obtain ⟨c', hc⟩ : ∃ c' : ℂ, c' = (starRingEnd ℂ) (c s) := ⟨_, rfl⟩
  rw [← hβ, ← hc]
  linear_combination (c' * E * (1 / 2 * β * a₁ + Complex.I / 2 * β * κ * L.tail q + Complex.I / 2 * b)) * Kκ - (c' * E * (1 / 2) * β * a₁ * (K * κ)) * Complex.I_sq
/-- What keeps the answer of the state from following Schrödinger's equation exactly. -/
noncomputable def off (L : Law ι W) (K R : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (Ψ : (ι → ℝ) → W) (s : ℝ) : W :=
  -(Complex.I • ∫ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) • (L.energy q (Ψ q) - L.energy (q₀ s) (Ψ q)))
    + ∫ q, (moves' L K R q₀ p M c A s q + Complex.I * K / 2 * turn L K (fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q)) (fun i => packet₁ K R q₀ p M c A i s) (fun i j => packetₘ K R q₀ p M c A i j s) q) • Ψ q

/-- The packet turned around in the equation is continuous. -/
theorem turn_cont {L : Law ι W} {n : ℕ} (o : L.Smooth n) (K : ℝ) {k : Set (ι → ℝ)} {f : (ι → ℝ) → ℂ} {f₁ : ι → (ι → ℝ) → ℂ} {f₂ : ι → ι → (ι → ℝ) → ℂ} (t : Test k f f₁ f₂) : Continuous (turn L K f f₁ f₂) := by
  have c := t.cont
  have c₁ := t.cont₁
  have c₂ := t.cont₂
  have G : ∀ i j, Continuous fun q => (L.metric q i j : ℂ) := fun i j => Complex.continuous_ofReal.comp (o.metric i j).continuous
  have b : ∀ i, Continuous fun q => (L.shift q i : ℂ) := fun i => Complex.continuous_ofReal.comp (o.shift i).continuous
  have a : ∀ i, Continuous fun q => (L.first q i : ℂ) := fun i => Complex.continuous_ofReal.comp (o.first i).continuous
  have V : Continuous fun q => (L.V q : ℂ) := Complex.continuous_ofReal.comp o.V.continuous
  have d : Continuous fun q => (L.fade q : ℂ) := Complex.continuous_ofReal.comp o.fade.continuous
  have z : Continuous fun q => (L.tail q : ℂ) := Complex.continuous_ofReal.comp o.tail.continuous
  unfold turn
  exact ((continuous_const.mul (((continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (G i j).mul (c₂ i j)).add (continuous_finset_sum _ fun i _ => (a i).mul (c₁ i))).add (z.mul c))).sub
    (continuous_const.mul ((continuous_finset_sum _ fun i _ => (b i).mul (c₁ i)).add (d.mul c)))).sub (V.mul c)

omit [DecidableEq ι] in
/-- Outside the set nothing is left of the wave turned around. -/
theorem turn_out [DecidableEq ι] (L : Law ι W) (K : ℝ) {k : Set (ι → ℝ)} {f : (ι → ℝ) → ℂ} {f₁ : ι → (ι → ℝ) → ℂ} {f₂ : ι → ι → (ι → ℝ) → ℂ} (t : Test k f f₁ f₂) {q : ι → ℝ} (hq : q ∉ k) : turn L K f f₁ f₂ q = 0 := by
  simp [turn, t.zero q hq, fun i => t.zero₁ i q hq, fun i j => t.zero₂ i j q hq]

/-- **The change of the answer, exactly**: the energy that the content has on the history, and what is off. -/
theorem told_moves [CompleteSpace W] {L : Law ι W} {n : ℕ} (o : L.Smooth n) {K : ℝ} (K0 : 0 < K) {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A)
    {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) (so : Obeys L K (tube T R q₀) Ψ) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasDerivAt (fun s => told K R q₀ p M c A Ψ s) (-(Complex.I • L.energy (q₀ s) (told K R q₀ p M c A Ψ s)) + off L K R q₀ p M c A Ψ s) s := by
  have hs' := Ioo_subset_Icc_self hs
  have lk := looks o R0 K y g
  have te := tests (R := R) R0 K g hs'
  refine (seen_moves lk cΨ hs).congr_deriv ?_
  have small : ∀ {f : (ι → ℝ) → W}, Continuous f → (∀ q ∉ tube T R q₀, f q = 0) → Integrable f := fun cf zf => cf.integrable_of_hasCompactSupport (HasCompactSupport.intro lk.bounded zf)
  have i₁ : Integrable fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q) • L.energy q (Ψ q) := small (te.cont.smul (o.energy.continuous.clm_apply cΨ)) fun q hq => by rw [te.zero q hq, zero_smul]
  have i₂ : Integrable fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q) • Ψ q := small (te.cont.smul cΨ) fun q hq => by rw [te.zero q hq, zero_smul]
  have i₃ : Integrable fun q => L.energy (q₀ s) ((starRingEnd ℂ) (packet K R q₀ p M c A s q) • Ψ q) := (L.energy (q₀ s)).integrable_comp i₂
  have i₄ : Integrable fun q => moves' L K R q₀ p M c A s q • Ψ q := small ((slice lk.cont' hs').smul cΨ) fun q hq => by rw [lk.zero' s hs' q hq, zero_smul]
  have i₅ : Integrable fun q => turn L K (fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q)) (fun i => packet₁ K R q₀ p M c A i s) (fun i j => packetₘ K R q₀ p M c A i j s) q • Ψ q := small ((turn_cont o K te).smul cΨ) fun q hq => by rw [turn_out L K te hq, zero_smul]
  have i₆ : Integrable fun q => (Complex.I * K / 2) • turn L K (fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q)) (fun i => packet₁ K R q₀ p M c A i s) (fun i j => packetₘ K R q₀ p M c A i j s) q • Ψ q := i₅.smul _
  have sum : ∫ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) • (L.energy q (Ψ q) - L.energy (q₀ s) (Ψ q)) = (∫ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) • L.energy q (Ψ q)) - L.energy (q₀ s) (told K R q₀ p M c A Ψ s) := by
    rw [told, ← ContinuousLinearMap.integral_comp_comm _ i₂, ← integral_sub i₁ i₃]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [smul_sub, map_smul]
  have K1 : (K : ℂ) ≠ 0 := by exact_mod_cast K0.ne'
  rw [off, sum]
  simp only [add_smul, mul_smul]
  rw [integral_add i₄ i₆, integral_smul, so _ _ _ te, smul_smul, smul_sub]
  have : Complex.I * K / 2 * (2 * (K : ℂ)⁻¹) = Complex.I := by field_simp
  rw [this]
  abel_nf

/-- The part at the rim can be summed. -/
theorem rim_adds {L : Law ι W} {n : ℕ} (o : L.Smooth n) {K : ℝ} (K1 : 1 ≤ K) {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A)
    {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Integrable fun q => ((front K [] (q - q₀ s) : ℂ) * ((starRingEnd ℂ) (c s) * (Complex.exp (-(Complex.I * K * phase (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s))) * hem L R q₀ p M (K⁻¹, s, q - q₀ s)))) • Ψ q := by
  have cs : Continuous fun q : ι → ℝ => q - q₀ s := by fun_prop
  have cf : Continuous fun q : ι → ℝ => (front K [] (q - q₀ s) : ℂ) := Complex.continuous_ofReal.comp ((front_cont K []).comp cs)
  have ch : Continuous fun q : ι → ℝ => hem L R q₀ p M (K⁻¹, s, q - q₀ s) := (hem_cont (R := R) o y g).comp_continuous (by fun_prop) fun q => ⟨⟨by positivity, inv_le_one_of_one_le₀ K1⟩, hs, trivial⟩
  have ce : Continuous fun q : ι → ℝ => Complex.exp (-(Complex.I * K * phase (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s))) := by unfold phase bend; fun_prop
  refine ((cf.mul (continuous_const.mul (ce.mul ch))).smul cΨ).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (q₀ s) |R|) fun q hq => ?_)
  have out := cut_far R0 (ball_far R _ hq).le
  rw [hem_zero L R q₀ p M K⁻¹ s out.2.1 out.2.2]
  simp

/-- **What is off, in its five parts.** -/
theorem off_parts {L : Law ι W} {n : ℕ} (o : L.Smooth n) {K : ℝ} (K1 : 1 ≤ K) {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A)
    {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    off L K R q₀ p M c A Ψ s = -(Complex.I • ∫ q, ((front K [] (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • ContinuousLinearMap.id ℝ (W →L[ℂ] W) (L.energy (q₀ s + ContinuousLinearMap.id ℝ (ι → ℝ) (q - q₀ s)) - given L.energy (q₀ s) 1 (ContinuousLinearMap.id ℝ (ι → ℝ) (q - q₀ s))) (Ψ q))
      + (-(Complex.I * K / 2) • (∫ q, ((front K [] (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • scale W (around L (here q₀ p M s + away ι (q - q₀ s)) - given (around L) (here q₀ p M s) 3 (away ι (q - q₀ s))) (Ψ q))
      + (1 / 2 : ℂ) • (∫ q, ((front K [] (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • scale W (beneath L (here q₀ p M s + away ι (q - q₀ s)) - given (beneath L) (here q₀ p M s) 1 (away ι (q - q₀ s))) (Ψ q))
      + (Complex.I * (K : ℂ)⁻¹ / 2) • (∫ q, ((front K [] (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • scale W ((fun q => (L.tail q : ℂ)) (q₀ s + ContinuousLinearMap.id ℝ (ι → ℝ) (q - q₀ s)) - given (fun q => (L.tail q : ℂ)) (q₀ s) 0 (ContinuousLinearMap.id ℝ (ι → ℝ) (q - q₀ s))) (Ψ q))
      + ∫ q, ((front K [] (q - q₀ s) : ℂ) * ((starRingEnd ℂ) (c s) * (Complex.exp (-(Complex.I * K * phase (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s))) * hem L R q₀ p M (K⁻¹, s, q - q₀ s)))) • Ψ q) := by
  have K0 : 0 < K := by linarith
  have back : ∀ q : ι → ℝ, q₀ s + (q - q₀ s) = q := fun q => add_sub_cancel _ _
  have g1 : ∀ x : ι → ℝ, given L.energy (q₀ s) 1 x = L.energy (q₀ s) := fun x => by rw [given, Finset.sum_range_one, iteratedFDeriv_zero_apply]; simp
  have g0 : ∀ x : ι → ℝ, given (fun q => (L.tail q : ℂ)) (q₀ s) 0 x = 0 := fun x => by rw [given, Finset.sum_range_zero]
  have add : ∀ {X : (ι → ℝ) → ℂ}, Continuous X → Integrable fun q => ((front K [] (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • scale W (X q) (Ψ q) := fun cX => beside_adds R0 K q₀ p M c A s [] (((scale W).continuous.comp cX).clm_apply cΨ)
  have cs : Continuous fun q : ι → ℝ => q - q₀ s := by fun_prop
  have sh : Continuous fun q : ι → ℝ => here q₀ p M s + away ι (q - q₀ s) := continuous_const.add ((away ι).continuous.comp cs)
  have x₂ := add (X := fun q => around L (here q₀ p M s + away ι (q - q₀ s)) - given (around L) (here q₀ p M s) 3 (away ι (q - q₀ s))) (((around_smooth o).continuous.comp sh).sub ((given_cont (around L) (here q₀ p M s) 3).comp ((away ι).continuous.comp cs)))
  have x₃ := add (X := fun q => beneath L (here q₀ p M s + away ι (q - q₀ s)) - given (beneath L) (here q₀ p M s) 1 (away ι (q - q₀ s))) (((beneath_smooth o).continuous.comp sh).sub ((given_cont (beneath L) (here q₀ p M s) 1).comp ((away ι).continuous.comp cs)))
  have x₄ := add (X := fun q => (L.tail q : ℂ)) (Complex.continuous_ofReal.comp o.tail.continuous)
  have x₅ : Integrable fun q => ((front K [] (q - q₀ s) : ℂ) * ((starRingEnd ℂ) (c s) * (Complex.exp (-(Complex.I * K * phase (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s))) * hem L R q₀ p M (K⁻¹, s, q - q₀ s)))) • Ψ q := rim_adds o K1 R0 y g cΨ hs
  have point : ∀ q, (moves' L K R q₀ p M c A s q + Complex.I * K / 2 * turn L K (fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q)) (fun i => packet₁ K R q₀ p M c A i s) (fun i j => packetₘ K R q₀ p M c A i j s) q) • Ψ q
      = -(Complex.I * K / 2) • (((front K [] (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • scale W (around L (here q₀ p M s + away ι (q - q₀ s)) - given (around L) (here q₀ p M s) 3 (away ι (q - q₀ s))) (Ψ q))
      + (1 / 2 : ℂ) • (((front K [] (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • scale W (beneath L (here q₀ p M s + away ι (q - q₀ s)) - given (beneath L) (here q₀ p M s) 1 (away ι (q - q₀ s))) (Ψ q))
      + (Complex.I * (K : ℂ)⁻¹ / 2) • (((front K [] (q - q₀ s) : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • scale W (L.tail q) (Ψ q))
      + ((front K [] (q - q₀ s) : ℂ) * ((starRingEnd ℂ) (c s) * (Complex.exp (-(Complex.I * K * phase (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s))) * hem L R q₀ p M (K⁻¹, s, q - q₀ s)))) • Ψ q := fun q => by
    rw [rest_parts o K0.ne' R g s q]
    simp only [front_nil, Complex.ofReal_one, one_mul, scale_apply, smul_smul, ← add_smul]
    congr 1
    ring
  rw [off]
  simp only [ContinuousLinearMap.id_apply, back, g1, g0, sub_zero, ContinuousLinearMap.sub_apply, front_nil, Complex.ofReal_one, one_mul] at x₂ x₃ x₄ x₅ point ⊢
  have y₂ : Integrable fun q => -(Complex.I * K / 2) • ((starRingEnd ℂ) (packet K R q₀ p M c A s q)) • scale W (around L (here q₀ p M s + away ι (q - q₀ s)) - given (around L) (here q₀ p M s) 3 (away ι (q - q₀ s))) (Ψ q) := x₂.smul _
  have y₃ : Integrable fun q => (1 / 2 : ℂ) • ((starRingEnd ℂ) (packet K R q₀ p M c A s q)) • scale W (beneath L (here q₀ p M s + away ι (q - q₀ s)) - given (beneath L) (here q₀ p M s) 1 (away ι (q - q₀ s))) (Ψ q) := x₃.smul _
  have y₄ : Integrable fun q => (Complex.I * (K : ℂ)⁻¹ / 2) • ((starRingEnd ℂ) (packet K R q₀ p M c A s q)) • scale W (L.tail q) (Ψ q) := x₄.smul _
  simp only [point]
  rw [integral_add (by exact (y₂.add y₃).add y₄) x₅, integral_add (by exact y₂.add y₃) y₄, integral_add y₂ y₃, integral_smul, integral_smul, integral_smul]

omit [InnerProductSpace ℂ W] in
theorem five (a b c d e : W) : ‖a + (b + c + d + e)‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have h₁ := norm_add_le a (b + c + d + e)
  have h₂ := norm_add_le (b + c + d) e
  have h₃ := norm_add_le (b + c) d
  have h₄ := norm_add_le b c
  linarith

/-- The five estimates together. -/
theorem sums (K : ℝ) (K1 : 1 ≤ K) {C₁ C₂ C₃ C₄ C₅ B w a₁ a₂ a₃ a₄ a₅ : ℝ} (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃) (h₄ : 0 ≤ C₄) (h₅ : 0 ≤ C₅) (B0 : 0 ≤ B) (w0 : 0 ≤ w) (n : ℕ)
    (e₁ : a₁ ≤ C₁ / √K ^ 1 * B + C₁ / √K ^ (n + 1) * w) (e₂ : a₂ ≤ C₂ / √K ^ 3 * B + C₂ / √K ^ (n + 2 + 1) * w) (e₃ : a₃ ≤ C₃ / √K ^ 1 * B + C₃ / √K ^ (n + 1) * w) (e₄ : a₄ ≤ C₄ / √K ^ 0 * B + C₄ / √K ^ (n + 1) * w) (e₅ : a₅ ≤ C₅ / √K ^ (n + 1) * w) :
    a₁ + K / 2 * a₂ + 1 / 2 * a₃ + K⁻¹ / 2 * a₄ + a₅ ≤ (C₁ + C₂ + C₃ + C₄ + C₅) / √K * B + (C₁ + C₂ + C₃ + C₄ + C₅) / √K ^ (n + 1) * w := by
  have K0 : 0 < K := by linarith
  have r1 : 1 ≤ √K := Real.one_le_sqrt.mpr K1
  have sq : K = √K ^ 2 := (Real.sq_sqrt K0.le).symm
  obtain ⟨r, hr⟩ : ∃ r, r = √K := ⟨_, rfl⟩
  rw [← hr] at r1 sq e₁ e₂ e₃ e₄ e₅ ⊢
  have r0 : 0 < r := by linarith
  subst sq
  have z : ∀ {C : ℝ}, 0 ≤ C → 0 ≤ C / r * B := fun h => by positivity
  have z' : ∀ {C : ℝ}, 0 ≤ C → 0 ≤ C / r ^ (n + 1) * w := fun h => by positivity
  have f₂ : r ^ 2 / 2 * a₂ ≤ C₂ / r * B + C₂ / r ^ (n + 1) * w := by
    calc _ ≤ r ^ 2 / 2 * (C₂ / r ^ 3 * B + C₂ / r ^ (n + 2 + 1) * w) := mul_le_mul_of_nonneg_left e₂ (by positivity)
      _ = 1 / 2 * (C₂ / r * B + C₂ / r ^ (n + 1) * w) := by rw [show n + 2 + 1 = (n + 1) + 2 by ring, pow_add r (n + 1) 2]; field_simp
      _ ≤ _ := by linarith [z h₂, z' h₂]
  have f₄ : (r ^ 2)⁻¹ / 2 * a₄ ≤ C₄ / r * B + C₄ / r ^ (n + 1) * w := by
    have i1 : (r ^ 2)⁻¹ ≤ 1 / r := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le r0 (by nlinarith)
    have i2 : (r ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ r1)
    have i0 : 0 ≤ (r ^ 2)⁻¹ := by positivity
    calc _ ≤ (r ^ 2)⁻¹ / 2 * (C₄ / r ^ 0 * B + C₄ / r ^ (n + 1) * w) := mul_le_mul_of_nonneg_left e₄ (by positivity)
      _ = 1 / 2 * ((r ^ 2)⁻¹ * (C₄ * B)) + 1 / 2 * ((r ^ 2)⁻¹ * (C₄ / r ^ (n + 1) * w)) := by rw [pow_zero, div_one]; ring
      _ ≤ 1 / 2 * (1 / r * (C₄ * B)) + 1 / 2 * (1 * (C₄ / r ^ (n + 1) * w)) := by gcongr
      _ = 1 / 2 * (C₄ / r * B) + 1 / 2 * (C₄ / r ^ (n + 1) * w) := by ring
      _ ≤ _ := by linarith [z h₄, z' h₄]
  rw [pow_one] at e₁ e₃
  have all : (C₁ + C₂ + C₃ + C₄ + C₅) / r * B + (C₁ + C₂ + C₃ + C₄ + C₅) / r ^ (n + 1) * w = (C₁ / r * B + C₁ / r ^ (n + 1) * w) + (C₂ / r * B + C₂ / r ^ (n + 1) * w) + (C₃ / r * B + C₃ / r ^ (n + 1) * w) + (C₄ / r * B + C₄ / r ^ (n + 1) * w) + (C₅ / r * B + C₅ / r ^ (n + 1) * w) := by ring
  rw [all]
  linarith [z h₃, z' h₃, z h₅]

/-- **Every state, every history, any metric.** `L` is any equation without time that has a smooth metric, a smooth shift and a smooth potential. `Ψ` is any continuous state that obeys it near a history. Take any history of the heavy variables that obeys Hamilton's equations, and ask the state what the content is while the heavy variables go along it (`told`). The answer follows Schrödinger's equation with the energy that the content has on this history. The error is `C / √K` times the answer and its neighbours, and a part that falls with any power of `1 / √K` one wants, for the rest of the state. -/
theorem any_time [CompleteSpace W] (n : ℕ) {L : Law ι W} (o : L.Smooth n) (self : ∀ q x y, ⟪L.energy q x, y⟫_ℂ = ⟪x, L.energy q y⟫_ℂ) {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R)
    {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → Obeys L K (tube T R q₀) Ψ →
      ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ s l‖ ≤ B) → ∀ w, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ w) →
      ∀ φ : ℝ → W, ContinuousOn φ (Icc 0 T) → (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • L.energy (q₀ s) (φ s))) s) → φ 0 = told K R q₀ p M c A Ψ 0 → ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ t - φ t‖ ≤ C / √K * B + C / √K ^ (n + 1) * w := by
  have path : ContinuousOn (here q₀ p M) (Icc 0 T) := (doing y g).1.prodMk continuousOn_const
  have tail' : ContDiff ℝ (n + 1 : ℕ) fun q => (L.tail q : ℂ) := Complex.ofRealCLM.contDiff.comp o.tail
  obtain ⟨C₁, C₁0, h₁⟩ := beside_part (ContinuousLinearMap.id ℝ (W →L[ℂ] W)) 0 (a := 1) (n := n) (by omega) o.energy R0 y.cont (ContinuousLinearMap.id ℝ (ι → ℝ)) (q₀ := q₀) (p := p) (c := c) (A := A) g.held
  obtain ⟨C₂, C₂0, h₂⟩ := beside_part (scale W) 0 (a := 3) (n := n + 2) (by omega) (around_smooth o) R0 path (away ι) (q₀ := q₀) (p := p) (c := c) (A := A) g.held
  obtain ⟨C₃, C₃0, h₃⟩ := beside_part (scale W) 0 (a := 1) (n := n) (by omega) (beneath_smooth o) R0 path (away ι) (q₀ := q₀) (p := p) (c := c) (A := A) g.held
  obtain ⟨C₄, C₄0, h₄⟩ := beside_part (scale W) 0 (a := 0) (n := n) (by omega) tail' R0 y.cont (ContinuousLinearMap.id ℝ (ι → ℝ)) (q₀ := q₀) (p := p) (c := c) (A := A) g.held
  obtain ⟨C₅, C₅0, h₅⟩ := beside_rim (W := W) 0 (n + 1) R0 (hem_cont (R := R) o y g) (fun κ s x h => hem_zero L R q₀ p M κ s (cut_near R0 h).2.1 (cut_near R0 h).2.2) (fun κ s x h => hem_zero L R q₀ p M κ s (cut_far R0 h).2.1 (cut_far R0 h).2.2) (q₀ := q₀) (p := p) (c := c) (A := A) g.held
  refine ⟨(C₁ + C₂ + C₃ + C₄ + C₅) * T, by positivity, fun K K1 Ψ cΨ so B B0 hB w hw φ cφ dφ start t ht => ?_⟩
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  have w0 : 0 ≤ w := (weight_nonneg K R q₀ M c Ψ 0).trans (hw 0 ⟨le_rfl, T0⟩)
  have lk := looks o R0 K y g
  have main := close (ε := (C₁ + C₂ + C₃ + C₄ + C₅) / √K * B + (C₁ + C₂ + C₃ + C₄ + C₅) / √K ^ (n + 1) * w) (H := fun s => L.energy (q₀ s)) (x := fun s => told K R q₀ p M c A Ψ s)
    (r := fun s => off L K R q₀ p M c A Ψ s) (fun s _ => self _) (smooth_sum lk.bounded lk.cont lk.zero cΨ) cφ (fun s hs => told_moves o K0 R0 y g cΨ so hs) dφ start (fun s hs => ?_) ht
  · refine main.trans ((mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_eq ?_)
    ring
  have hs' := Ioo_subset_Icc_self hs
  have nb : ∀ l : List ι, l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ s l‖ ≤ B := hB s hs'
  have ws := hw s hs'
  have e₁ := h₁ K K1 Ψ cΨ s hs' [] rfl B B0 fun l _ hl => nb l (by omega)
  have e₂ := h₂ K K1 Ψ cΨ s hs' [] rfl B B0 fun l _ hl => nb l (by omega)
  have e₃ := h₃ K K1 Ψ cΨ s hs' [] rfl B B0 fun l _ hl => nb l (by omega)
  have e₄ := h₄ K K1 Ψ cΨ s hs' [] rfl B B0 fun l _ hl => nb l (by omega)
  have e₅ := h₅ K K1 Ψ cΨ s hs' [] rfl
  show ‖off L K R q₀ p M c A Ψ s‖ ≤ _
  rw [off_parts o K1 R0 y g cΨ hs']
  have r1 : 1 ≤ √K := Real.one_le_sqrt.mpr K1
  have sq : K = √K ^ 2 := (Real.sq_sqrt K0.le).symm
  have n₁ : ‖Complex.I‖ = 1 := Complex.norm_I
  have n₂ : ‖-(Complex.I * K / 2)‖ = K / 2 := by rw [norm_neg, norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg K0.le]; norm_num
  have n₃ : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have n₄ : ‖Complex.I * (K : ℂ)⁻¹ / 2‖ = K⁻¹ / 2 := by rw [norm_div, norm_mul, Complex.norm_I, norm_inv, Complex.norm_real, Real.norm_of_nonneg K0.le]; norm_num
  have up : ∀ {a b C : ℝ} {m : ℕ}, 0 ≤ C → a ≤ b + C / √K ^ m * weight K R q₀ M c Ψ s → a ≤ b + C / √K ^ m * w := fun C0 h => h.trans (by gcongr)
  refine (five _ _ _ _ _).trans ?_
  rw [norm_neg, norm_smul, norm_smul, norm_smul, norm_smul, n₁, n₂, n₃, n₄, one_mul]
  refine (sums K K1 C₂0 C₃0 C₄0 C₅0 B0 w0 n (up C₁0 e₁) (up C₂0 e₂) (up C₃0 e₃) (up C₄0 e₄) (e₅.trans (by gcongr)))
end

#print axioms scale_apply
#print axioms here_away
#print axioms brim_joint
#print axioms brim_cont
#print axioms hem_cont
#print axioms brim_zero
#print axioms hem_zero
#print axioms beneath_one
#print axioms rest_parts
#print axioms turn_cont
#print axioms turn_out
#print axioms told_moves
#print axioms rim_adds
#print axioms off_parts
#print axioms five
#print axioms sums
#print axioms any_time
end Anytime
