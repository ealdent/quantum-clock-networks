import Anyhistory

/- **The first three orders of Hamilton's function near a history.**

Hamilton's function is taken at the distance `x` from the history and with the slope that the phase of the packet has there. This is one smooth function of `x` and of what the history is doing at the moment (`around`). **What is proved.** Its value, its slope and its bend at the history are what `Anyhistory.three` says (`around_three`). The phase of the packet takes them away. -/
namespace Anyorders
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory Anylaw Anywave Anypart Anyhistory

variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem line₁ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → F} (o : ContDiff ℝ 2 f) (q x : E) (t : ℝ) : HasDerivAt (fun t : ℝ => f (q + t • x)) (fderiv ℝ f (q + t • x) x) t :=
  ((o.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t ((((hasDerivAt_id t).smul_const x).const_add q).congr_deriv (one_smul ℝ x))

theorem line₂ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → F} (o : ContDiff ℝ 2 f) (q x : E) (t : ℝ) : HasDerivAt (fun t : ℝ => fderiv ℝ f (q + t • x) x) (fderiv ℝ (fderiv ℝ f) (q + t • x) x x) t := by
  have o' : ContDiff ℝ 1 (fderiv ℝ f) := o.fderiv_right (by norm_num)
  have := ((o'.differentiable le_rfl) _).hasFDerivAt.comp_hasDerivAt t ((((hasDerivAt_id t).smul_const x).const_add q).congr_deriv (one_smul ℝ x))
  exact (ContinuousLinearMap.apply ℝ F x).hasFDerivAt.comp_hasDerivAt t this

/-- The first three orders in one direction, from the slopes along a line. -/
theorem given_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → F} (o : ContDiff ℝ 2 G) (e y : E) {g₁ : ℝ → F} {g₂ : F} (d₁ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G (e + t • y)) (g₁ t) t) (d₂ : HasDerivAt g₁ g₂ 0) :
    given G e 3 y = G e + g₁ 0 + (1 / 2 : ℝ) • g₂ := by
  have a : g₁ = fun t : ℝ => fderiv ℝ G (e + t • y) y := funext fun t => (d₁ t).unique (line₁ o e y t)
  have b : g₂ = fderiv ℝ (fderiv ℝ G) e y y := by
    rw [a] at d₂
    have := d₂.unique (line₂ o e y 0)
    rwa [zero_smul, add_zero] at this
  have two : iteratedFDeriv ℝ 2 G e (fun _ => y) = fderiv ℝ (fderiv ℝ G) e y y := by rw [iteratedFDeriv_two_apply]
  rw [given, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, two, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, a, b]
  simp

/-- What the history is doing at a moment: its place, its momentum and the width of the packet. -/
abbrev Now (ι : Type*) := (ι → ℝ) × (ι → ℝ) × (ι → ι → ℂ)

/-- **Hamilton's function around the history**, at a distance and with the slope of the phase there. -/
noncomputable def around (L : Law ι W) (z : Now ι × (ι → ℝ)) : ℂ := symbol L (z.1.1 + z.2) (pace z.1.2.1 z.1.2.2 z.2)
/-- What the width and the order of the factors add, around the history. -/
noncomputable def beneath (L : Law ι W) (z : Now ι × (ι → ℝ)) : ℂ := trace L (z.1.1 + z.2) (pace z.1.2.1 z.1.2.2 z.2) z.1.2.2

theorem place_smooth {m : ℕ} {f : (ι → ℝ) → ℝ} (o : ContDiff ℝ m f) : ContDiff ℝ m fun z : Now ι × (ι → ℝ) => (f (z.1.1 + z.2) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (o.comp (by fun_prop))

theorem pace_smooth {m : ℕ} (i : ι) : ContDiff ℝ m fun z : Now ι × (ι → ℝ) => pace z.1.2.1 z.1.2.2 z.2 i := by
  have a : ContDiff ℝ m fun z : Now ι × (ι → ℝ) => (z.1.2.1 i : ℂ) := Complex.ofRealCLM.contDiff.comp (by fun_prop)
  have b : ∀ j, ContDiff ℝ m fun z : Now ι × (ι → ℝ) => (z.2 j : ℂ) := fun j => Complex.ofRealCLM.contDiff.comp (by fun_prop)
  have d : ∀ j, ContDiff ℝ m fun z : Now ι × (ι → ℝ) => z.1.2.2 i j := fun j => by fun_prop
  unfold pace bend
  exact a.add (ContDiff.sum fun j _ => (d j).mul (b j))

theorem around_smooth {L : Law ι W} {n : ℕ} (o : L.Smooth n) : ContDiff ℝ (n + 3 : ℕ) (around L) := by
  unfold around symbol
  exact ((ContDiff.sum fun i _ => ContDiff.sum fun j _ => ((place_smooth (o.metric i j)).mul (pace_smooth i)).mul (pace_smooth j)).add (contDiff_const.mul (ContDiff.sum fun i _ => (place_smooth (o.shift i)).mul (pace_smooth i)))).add (place_smooth o.V)

theorem beneath_smooth {L : Law ι W} {n : ℕ} (o : L.Smooth n) : ContDiff ℝ (n + 1 : ℕ) (beneath L) := by
  have h : ∀ i j, ContDiff ℝ (n + 1 : ℕ) fun q => L.metric q i j := fun i j => (o.metric i j).of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 3))
  have w : ∀ i j, ContDiff ℝ (n + 1 : ℕ) fun z : Now ι × (ι → ℝ) => z.1.2.2 i j := fun i j => by fun_prop
  unfold beneath trace
  exact ((ContDiff.sum fun i _ => ContDiff.sum fun j _ => (place_smooth (h i j)).mul (w i j)).add (ContDiff.sum fun i _ => (place_smooth (o.first i)).mul (pace_smooth i))).add (contDiff_const.mul (place_smooth o.fade))

theorem bend_times (N : ι → ι → ℂ) (t : ℝ) (x : ι → ℝ) (i : ι) : bend N (t • x) i = t * bend N x i := by
  rw [bend, bend, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul]; push_cast; ring

/-- **The value, the slope and the bend of Hamilton's function at the history.** -/
theorem around_three [DecidableEq ι] {L : Law ι W} {n : ℕ} (o : L.Smooth n) (q p : ι → ℝ) (N : ι → ι → ℂ) (x : ι → ℝ) : given (around L) ((q, p, N), 0) 3 (0, x) = three L p q N x := by
  have le2 : ((2 : ℕ) : WithTop ℕ∞) ≤ ((n + 3 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : 2 ≤ n + 3)
  have oh : ContDiff ℝ 2 (ham L p) := (ham_smooth o p).of_le le2
  have os : ∀ i, ContDiff ℝ 2 fun q => speed L p q i := fun i => (speed_smooth o p i).of_le le2
  have og : ∀ i j, ContDiff ℝ 2 fun q => L.metric q i j := fun i j => (o.metric i j).of_le le2
  obtain ⟨y, hy⟩ : ∃ y : ι → ℂ, y = bend N x := ⟨_, rfl⟩
  have along_line : ∀ t : ℝ, around L (((q, p, N), 0) + t • ((0 : Now ι), x)) = (ham L p (q + t • x) : ℂ) + 2 * ∑ i, (speed L p (q + t • x) i : ℂ) * ((t : ℂ) * y i) + ∑ i, ∑ j, (L.metric (q + t • x) i j : ℂ) * ((t : ℂ) * y i) * ((t : ℂ) * y j) := fun t => by
    have e : ((q, p, N), (0 : ι → ℝ)) + t • ((0 : Now ι), x) = ((q, p, N), t • x) := by simp
    rw [e, around]
    have e' : pace p N (t • x) = fun i => (p i : ℂ) + (t : ℂ) * y i := funext fun i => by rw [pace, bend_times, hy]
    show symbol L (q + t • x) (pace p N (t • x)) = _
    rw [e', symbol_step L o.even]
  have tt : ∀ (i : ι) (t : ℝ), HasDerivAt (fun t : ℝ => (t : ℂ) * y i) (y i) t := fun i t => by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (y i)
  have d₁ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => around L (((q, p, N), 0) + t • ((0 : Now ι), x)))
      ((fderiv ℝ (ham L p) (q + t • x) x : ℂ) + 2 * ∑ i, ((fderiv ℝ (fun q => speed L p q i) (q + t • x) x : ℂ) * ((t : ℂ) * y i) + (speed L p (q + t • x) i : ℂ) * y i)
        + ∑ i, ∑ j, (((fderiv ℝ (fun q => L.metric q i j) (q + t • x) x : ℂ) * ((t : ℂ) * y i) + (L.metric (q + t • x) i j : ℂ) * y i) * ((t : ℂ) * y j) + (L.metric (q + t • x) i j : ℂ) * ((t : ℂ) * y i) * y j)) t := fun t => by
    simp only [along_line]
    exact (((line₁ oh q x t).ofReal_comp).add ((HasDerivAt.fun_sum fun i _ => ((line₁ (os i) q x t).ofReal_comp).mul (tt i t)).const_mul 2)).add
      (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (((line₁ (og i j) q x t).ofReal_comp).mul (tt i t)).mul (tt j t))
  have d₂ := (((line₂ oh q x 0).ofReal_comp).add ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (((line₂ (os i) q x 0).ofReal_comp).mul (tt i 0)).add (((line₁ (os i) q x 0).ofReal_comp).mul_const (y i))).const_mul 2)).add
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ((((((line₂ (og i j) q x 0).ofReal_comp).mul (tt i 0)).add (((line₁ (og i j) q x 0).ofReal_comp).mul_const (y i))).mul (tt j 0))).add ((((line₁ (og i j) q x 0).ofReal_comp).mul (tt i 0)).mul_const (y j)))
  have key := given_line ((around_smooth o).of_le le2) ((q, p, N), 0) ((0 : Now ι), x) d₁ d₂
  rw [key]
  have v : around L ((q, p, N), 0) = ham L p q := by
    have := along_line 0
    rw [zero_smul, add_zero] at this
    rw [this]
    simp
  have h₁ : ∀ f : (ι → ℝ) → ℝ, (fderiv ℝ f q x : ℂ) = ∑ k, (hill f q k : ℂ) * x k := fun f => by rw [hill_sum]; push_cast; rfl
  have h₂ : (fderiv ℝ (fderiv ℝ (ham L p)) q x x : ℂ) = 2 * ∑ i, (x i : ℂ) * ∑ j, (bowl (ham L p) q i j : ℂ) * x j := by
    have := bowl_sum (ham L p) q x
    have e : fderiv ℝ (fderiv ℝ (ham L p)) q x x = 2 * ∑ i, x i * ∑ j, bowl (ham L p) q i j * x j := by rw [← this]; ring
    rw [e]
    push_cast
    rfl
  simp only [zero_smul, add_zero, Complex.ofReal_zero, zero_mul, mul_zero, zero_add, v, Pi.add_apply, Pi.mul_apply, Finset.sum_const_zero]
  rw [h₂, h₁ (ham L p), three, ← hy]
  simp only [h₁]
  have g : ∑ i, ∑ j, ((L.metric q i j : ℂ) * y i * y j + (L.metric q i j : ℂ) * y i * y j) = 2 * ∑ i, ∑ j, (L.metric q i j : ℂ) * y i * y j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have g' : ∑ i, ((∑ k, (hill (fun q => speed L p q i) q k : ℂ) * x k) * y i + (∑ k, (hill (fun q => speed L p q i) q k : ℂ) * x k) * y i) = 2 * ∑ i, (∑ k, (shear L p q i k : ℂ) * x k) * y i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [shear]; ring
  rw [Complex.real_smul]
  push_cast
  rw [g, g']
  ring

#print axioms line₁
#print axioms line₂
#print axioms given_line
#print axioms place_smooth
#print axioms pace_smooth
#print axioms around_smooth
#print axioms beneath_smooth
#print axioms bend_times
#print axioms around_three
end Anyorders
