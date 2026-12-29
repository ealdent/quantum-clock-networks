import Origin

/- Walls. In general relativity curvature, matter and the turning of the axes act on the logarithms of the lengths like walls: each is a function of these logarithms, times something that acts on the rest. If there is one direction in which all walls fade away, some state never comes back. -/
namespace Walls
open Kasner MeasureTheory Filter Metric Typical Bare Beats Flight Origin
open scoped Topology InnerProductSpace ContDiff

variable {I : Type*}

/-- The function `W` fades away in the direction `p` and in all directions near it. -/
def Fading (W : (I → ℝ) → ℂ) (p : I → ℝ) : Prop := ∃ O : Set (I → ℝ), IsOpen O ∧ p ∈ O ∧ ∃ T K : ℝ, 0 ≤ K ∧ ∀ t, T ≤ t → ∀ v ∈ O, ‖W (t • v)‖ ≤ K / t ^ 2

theorem Fading.add {W W' : (I → ℝ) → ℂ} {p : I → ℝ} (h : Fading W p) (h' : Fading W' p) : Fading (fun x => W x + W' x) p := by
  obtain ⟨O, o, m, T, K, K0, b⟩ := h
  obtain ⟨O', o', m', T', K', K0', b'⟩ := h'
  refine ⟨O ∩ O', o.inter o', ⟨m, m'⟩, max T T', K + K', by positivity, fun t ht v hv => (norm_add_le _ _).trans ?_⟩
  rw [add_div]
  exact add_le_add (b t ((le_max_left _ _).trans ht) v hv.1) (b' t ((le_max_right _ _).trans ht) v hv.2)

theorem Fading.congr {W W' : (I → ℝ) → ℂ} {p : I → ℝ} (h : Fading W p) (e : ∀ x, W x = W' x) : Fading W' p := (funext e : W = W') ▸ h

theorem Fading.mul {W : (I → ℝ) → ℂ} {p : I → ℝ} (h : Fading W p) (z : ℂ) : Fading (fun x => z * W x) p := by
  obtain ⟨O, o, m, T, K, K0, b⟩ := h
  refine ⟨O, o, m, T, ‖z‖ * K, by positivity, fun t ht v hv => ?_⟩
  rw [norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (b t ht v hv) (norm_nonneg _)

/-- **What fades away.** Let `W` grow at most like `e ^ s`, where `s` is a function of the direction that is negative at `p`. Then `W` fades away in the direction `p`. -/
theorem fading {W : (I → ℝ) → ℂ} {p : I → ℝ} {s : (I → ℝ) → ℝ} {C T : ℝ} (cs : Continuous s) (sp : s p < 0) (h : ∀ t, T ≤ t → ∀ v, s v < 0 → ‖W (t • v)‖ ≤ C * Real.exp (t * s v)) : Fading W p := by
  let k := -s p / 2
  have k0 : 0 < k := by show 0 < -s p / 2; linarith
  refine ⟨{v | s v < -k}, isOpen_lt cs continuous_const, by show s p < -(-s p / 2); linarith, max T 1, |C| * (2 / k ^ 2), by positivity, fun t ht v hv => ?_⟩
  have t0 : 0 < t := by linarith [(le_max_right T 1).trans ht]
  have hv : s v < -k := hv
  have e : Real.exp (t * s v) ≤ 2 / k ^ 2 / t ^ 2 := by
    have q := Real.quadratic_le_exp_of_nonneg (x := t * k) (by positivity)
    have m : Real.exp (t * s v) ≤ Real.exp (-(t * k)) := Real.exp_le_exp.mpr (by nlinarith)
    refine m.trans ?_
    rw [Real.exp_neg, div_div, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    nlinarith [mul_pos t0 k0]
  calc ‖W (t • v)‖ ≤ C * Real.exp (t * s v) := h t ((le_max_left _ _).trans ht) v (by linarith)
    _ ≤ |C| * (2 / k ^ 2 / t ^ 2) := mul_le_mul (le_abs_self C) e (Real.exp_pos _).le (abs_nonneg _)
    _ = _ := by ring

/-- A wall `e ^ s x` with `s` linear fades away in every direction with `s p < 0`. -/
theorem fading_exp {p : I → ℝ} (s : (I → ℝ) →L[ℝ] ℝ) (sp : s p < 0) : Fading (fun x => (Real.exp (s x) : ℂ)) p :=
  fading (C := 1) (T := 0) s.continuous sp fun t _ v _ => by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), map_smul, smul_eq_mul, one_mul]

variable [Fintype I] [DecidableEq I]
variable {J D : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ}

/-- **What the energy operator does to smooth states** of the quantities `x i`, joined with one fixed state of the rest: the squares of the momenta, and walls. The wall `a` is the function `W a` of the quantities `x i`, times something that acts on the rest and turns its fixed state into another one. So it takes the state `W a * f` of the quantities to the state `N a (W a * f)` of the universe. -/
def Acts {A : Type*} [Fintype A] (ι : D →ₗᵢ[ℂ] J) (H : D →ₗ[ℂ] J) (j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J) (c : I → ℝ) (W : A → (I → ℝ) → ℂ) (N : A → State (volume : Measure (I → ℝ)) →ₗ[ℂ] J) : Prop :=
  ∀ (f g : State (volume : Measure (I → ℝ))) (h : A → State (volume : Measure (I → ℝ))), ContDiff ℝ 2 f → (∀ x, g x = kin c f x) → (∀ a x, h a x = W a x * f x) → ∃ d : D, ι d = j f ∧ H d = j g + ∑ a, N a (h a)

/-- Walls that all fade away in one direction leave free flight there. -/
theorem fades {A : Type*} [Fintype A] {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J} {c : I → ℝ} {W : A → (I → ℝ) → ℂ} (cW : ∀ a, Continuous (W a)) {N : A → State (volume : Measure (I → ℝ)) →ₗ[ℂ] J} {C : A → ℝ} (bN : ∀ a f, ‖N a f‖ ≤ C a * ‖f‖)
    (acts : Acts ι H j c W N) {p : I → ℝ} (fade : ∀ a, Fading (W a) p) : ∃ O : Set (I → ℝ), IsOpen O ∧ p ∈ O ∧ ∃ T K : ℝ, 0 ≤ K ∧ Fades ι H j c O T K := by
  choose O o m T K K0 b using fade
  refine ⟨⋂ a, O a, isOpen_iInter_of_finite o, Set.mem_iInter.mpr m, 1 + ∑ a, |T a|, ∑ a, |C a| * K a, Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (K0 a), fun t ht f g fs live hg => ?_⟩
  have t0 : 0 < t := by have : 0 ≤ ∑ a, |T a| := Finset.sum_nonneg fun a _ => abs_nonneg _; linarith
  let h : A → State (volume : Measure (I → ℝ)) := fun a => mul (cW a) f
  obtain ⟨d, hd, e⟩ := acts f g h fs hg fun a x => rfl
  refine ⟨d, hd, ?_⟩
  rw [e, add_sub_cancel_left, Finset.sum_div, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun a _ => (bN a _).trans ?_
  have tT : T a ≤ t := by have := Finset.single_le_sum (f := fun a => |T a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a); have := le_abs_self (T a); linarith
  have hh : ‖h a‖ ≤ K a / t ^ 2 * ‖f‖ := bound (by have := K0 a; positivity) fun x => by
    show ‖W a x * f x‖ ≤ _
    by_cases z : f x = 0
    · rw [z, mul_zero, norm_zero, mul_zero]
    · have := b a t tT _ (Set.mem_iInter.mp (live x z) a)
      rw [smul_smul, mul_inv_cancel₀ t0.ne', one_smul] at this
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  calc C a * ‖h a‖ ≤ |C a| * (K a / t ^ 2 * ‖f‖) := mul_le_mul (le_abs_self _) hh (norm_nonneg _) (abs_nonneg _)
    _ = _ := by ring

/-- **A direction in which all walls fade away gives time for ever.** Let the energy operator of the universe act on smooth states of finitely many quantities as a sum of squares of momenta, of either sign, and any number of walls. If all walls fade away in one direction, then in every state that never changes, near every question with two or more "yes" states, there is one that tells time and law, for ever. -/
theorem time {A : Type*} [Fintype A] (w : World V ι U H ψ) (dense : DenseRange ι) (state : Decided.State ψ) {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J} {c : I → ℝ} (c0 : ∀ i, c i ≠ 0) {W : A → (I → ℝ) → ℂ} (cW : ∀ a, Continuous (W a))
    {N : A → State (volume : Measure (I → ℝ)) →ₗ[ℂ] J} {C : A → ℝ} (bN : ∀ a f, ‖N a f‖ ≤ C a * ‖f‖) (acts : Acts ι H j c W N) {p : I → ℝ} (p0 : p ≠ 0) (fade : ∀ a, Fading (W a) p) (k : ℕ) : Dense {c : Fin (k + 2) → D | Tells V ι ψ c} := by
  obtain ⟨O, o, m, T, K, K0, f⟩ := fades cW bN acts fade
  exact Origin.time w dense state c0 o m p0 K0 f k

/-- **Potentials.** The same if everything else is one function `W` of the quantities. -/
theorem potential (w : World V ι U H ψ) (dense : DenseRange ι) (state : Decided.State ψ) {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J} {c : I → ℝ} (c0 : ∀ i, c i ≠ 0) {W : (I → ℝ) → ℂ} (cW : Continuous W)
    (acts : ∀ f g : State (volume : Measure (I → ℝ)), ContDiff ℝ 2 f → (∀ x, g x = kin c f x + W x * f x) → ∃ d : D, ι d = j f ∧ H d = j g) {p : I → ℝ} (p0 : p ≠ 0) (fade : Fading W p) (k : ℕ) : Dense {c : Fin (k + 2) → D | Tells V ι ψ c} :=
  time (A := Unit) w dense state c0 (W := fun _ => W) (fun _ => cW) (N := fun _ => j.toLinearMap) (C := fun _ => 1) (fun _ f => by rw [one_mul]; exact (j.norm_map f).le)
    (fun f g h fs hg hh => by
      obtain ⟨d, hd, e⟩ := acts f (g + h ()) fs fun x => by rw [add_at, hg, hh]
      exact ⟨d, hd, by rw [e, map_add]; simp⟩) p0 (fun _ => fade) k

#print axioms fading
#print axioms fades
#print axioms time
#print axioms potential
end Walls
