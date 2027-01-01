import Mostgravity

/- **Gravity at many places with one equation for all of them.**

In `Mostgravity` a state obeys one equation of Hamilton and three of the momentum at every place. If the places act on each other, there may be no such states other than zero (`Nojoint`). Here the state has to obey only one equation: the sum over the places of the lapse times Hamilton's equation and of the shift times the equations of the momentum, for one lapse and one shift that are chosen once.

**What is proved.**
1. A state that obeys the equations of every place also obeys the one equation, for every lapse and every shift (`obeyed_one`). So the one equation asks less.
2. The histories of the one equation are those that the equations of Arnowitt, Deser and Misner give for this lapse and this shift (`same_motion`). Hamilton's function is the sum of the rules of all places (`law_ham`). Only this sum has to be zero. The rule of a single place can have any value.
3. Every state that obeys the one equation tells time, in the sense of `Mostgravity`: of the starts with momenta of at most `ρ`, those that neither tell time nor leave have together at most any chosen share of the state (`one_every`). Nothing else is asked of the state.
4. If its momenta are bounded and the state is not much smaller in the region than around it, the starts that do not tell time have together at most any chosen share of the weight of those that do (`one_share`).

The places can act on each other in any way: the curvature at a place can be any smooth function of the metrics at all places, for example the one of `Latticegravity`.

**What it means.** If the lapse is one at all places, the value of Hamilton's rule at a place is, up to the sign, the energy of matter without pressure that is at rest there. The times of such matter at all places are then one time. So this is the equation of relativity with dust in the time of the dust, where the amount of dust at each place is left open and can also be negative. Relativity with dust still has the rules of the momentum at every place. Here they need not be true one by one. This reading is not proved here.

**What this does not show.** The time belongs to the lapse that was chosen. It is not shown that other lapses give the same answers. On a lattice they need not. That there are states other than zero is not shown here. The other limits are those of `Mostgravity`. -/
namespace Onelapse
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Placegravity Strongweak Movingwave Gravitytime Historywave Anylaw Anyhistory Anylapse Anyevolution Anypart Manystarts Manytones Mostof Moststates Mostgood Mostgravity

variable {X : Type*} [Fintype X] [DecidableEq X] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- DeWitt's metrics of all places, added up with the lapse. -/
noncomputable def metric (N : X → (X × Pair → ℝ) → ℝ) (q : X × Pair → ℝ) (i j : X × Pair) : ℝ := ∑ x, N x q * dewitt x q i j
/-- The vectors of the momentum, added up with the shift. -/
noncomputable def drift (w : World X W) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) (q : X × Pair → ℝ) (i : X × Pair) : ℝ := ∑ y, S y q * w.β y q i
/-- The terms with one slope of all places, added up with the lapse. -/
noncomputable def single (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (q : X × Pair → ℝ) (i : X × Pair) : ℝ := ∑ x, N x q * w.a x q i
/-- The terms without a slope, added up with the lapse. -/
noncomputable def rest (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (q : X × Pair → ℝ) : ℝ := ∑ x, N x q * w.r x q
/-- The terms without a slope and with `i`, added up with the lapse and the shift. -/
noncomputable def loss (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) (q : X × Pair → ℝ) : ℝ := ∑ x, N x q * w.d x q + ∑ y, S y q * w.δ y q
/-- The curvature of all places, added up with the lapse. -/
noncomputable def bend (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (q : X × Pair → ℝ) : ℝ := ∑ x, N x q * pot w.Λ (w.R x) x q
/-- The energy of the content at all places for the lapse `N` and the shift `S`: `∑ N E + ∑ S P`. -/
noncomputable def power (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) (q : X × Pair → ℝ) : W →L[ℂ] W := ∑ x, N x q • w.E x q + ∑ y, S y q • w.P y q

/-- **The one equation for all places**, for the lapse `N` and the shift `S`. It is the sum over the places of the lapse times Hamilton's equation and of the shift times the equations of the momentum. -/
noncomputable def law (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) : Law (X × Pair) W :=
  weak (metric N) (drift w S) (single w N) (rest w N) (loss w N S) (bend w N) (half (power w N S))

/-- **A state that obeys the one equation for all places**, in its usual form, wherever space has a positive metric. The single equations of the places need not be true. -/
def Obeyed (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) (K : ℝ) (Ψ : (X × Pair → ℝ) → W) : Prop :=
  ∃ Ψ₁ Ψ₂, Solves (U X) K (metric N) (drift w S) (single w N) (rest w N) (loss w N S) (bend w N) (half (power w N S)) Ψ Ψ₁ Ψ₂

theorem all_fine {w : World X W} {n : ℕ} (o : w.Good n) {N : X → (X × Pair → ℝ) → ℝ} {S : X × Fin 3 → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X)) (sS : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (S y) (U X)) :
    Fine (U X) n (metric N) (drift w S) (single w N) (rest w N) (loss w N S) (bend w N) (half (power w N S)) := by
  have l₂ : ((n + 2 : ℕ) : WithTop ℕ∞) ≤ (n + 3 : ℕ) := by exact_mod_cast (by omega : n + 2 ≤ n + 3)
  have l₁ : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ (n + 3 : ℕ) := by exact_mod_cast (by omega : n + 1 ≤ n + 3)
  have f := fun x => place_fine (b := fun _ _ => 0) (h := half (w.E x)) x w.Λ (o.R x) (fun _ => contDiffOn_const) (o.a x) (o.r x) (o.d x) ((o.E x).const_smul _)
  exact {
    metric := fun i j => ContDiffOn.sum fun x _ => (sN x).mul ((f x).metric i j)
    even := fun q hq i j => Finset.sum_congr rfl fun x _ => by rw [(f x).even q hq i j]
    shift := fun i => ContDiffOn.sum fun y _ => (sS y).mul (o.β y i)
    single := fun i => ContDiffOn.sum fun x _ => ((sN x).of_le l₂).mul (o.a x i)
    rest := ContDiffOn.sum fun x _ => ((sN x).of_le l₁).mul (o.r x)
    loss := (ContDiffOn.sum fun x _ => ((sN x).of_le l₁).mul (o.d x)).add (ContDiffOn.sum fun y _ => ((sS y).of_le l₁).mul (o.δ y))
    V := ContDiffOn.sum fun x _ => (sN x).mul (f x).V
    energy := ((ContDiffOn.sum fun x _ => ((sN x).of_le l₁).smul (o.E x)).add (ContDiffOn.sum fun y _ => ((sS y).of_le l₁).smul (o.P y))).const_smul _ }

/-- The value of Hamilton's function of the one equation: the sum of the lapse times Hamilton's rule and of the shift times the momentum rules. -/
noncomputable def rule (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) (p q : X × Pair → ℝ) : ℝ := ∑ x, N x q * w.rule p q x + ∑ y, S y q * w.rule' p q y

theorem law_ham (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) (p q : X × Pair → ℝ) : ham (law w N S) p q = rule w N S p q := by
  have a : ∑ i, ∑ j, metric N q i j * p i * p j = ∑ x, N x q * ∑ i, ∑ j, dewitt x q i j * p i * p j := by
    simp only [metric, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := X))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
  have b : ∑ i, drift w S q i * p i = ∑ y, S y q * ∑ i, w.β y q i * p i := by
    simp only [drift, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  have c : ∀ x, w.rule p q x = ∑ i, ∑ j, dewitt x q i j * p i * p j + pot w.Λ (w.R x) x q := fun x => by
    rw [← ham_inl]
    simp [ham, World.laws, weak]
  show ∑ i, ∑ j, metric N q i j * p i * p j + 2 * ∑ i, drift w S q i * p i + bend w N q = _
  rw [a, b, rule]
  simp only [c, World.rule', bend, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have e : ∀ (y : X × Fin 3) (i : X × Pair), S y q * (2 * (w.β y q i * p i)) = 2 * (S y q * (w.β y q i * p i)) := fun _ _ => by ring
  simp only [e]
  ring

/-- The one equation with the factor two, in the form in which the theorems on all starts use it. -/
noncomputable def twice (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) : Law (X × Pair) W := total fun _ : Unit => times (law w N S) fun _ => 2

/-- **The histories are those of Arnowitt, Deser and Misner** for the lapse `N` and the shift `S`. -/
theorem same_motion (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) {T : ℝ} {q p : ℝ → X × Pair → ℝ} : Motion (twice w N S) T q p ↔ Motion (w.law N S) T q p := by
  have h : ∀ p, ham (twice w N S) p = ham (w.law N S) p := fun p => funext fun q => by
    have g := gravity_ham w N S p q
    rw [twice, ham_total, Fintype.sum_unique, law_ham, rule, ← g]
    ring
  have v : ∀ p q i, speed (twice w N S) p q i = speed (w.law N S) p q i := fun p q i => by
    simp only [speed, twice, World.law, total, times, law, weak, metric, drift, World.laws, Fintype.sum_sum_type, both, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
    simp only [mul_zero, Finset.sum_const_zero, add_zero, zero_add, Finset.mul_sum, mul_assoc]
  constructor
  · exact fun y => ⟨fun s hs i => by rw [← v]; exact y.goes s hs i, fun s hs i => by rw [← h]; exact y.pushed s hs i⟩
  · exact fun y => ⟨fun s hs i => by rw [v]; exact y.goes s hs i, fun s hs i => by rw [h]; exact y.pushed s hs i⟩

omit [DecidableEq X] in
/-- The energy of the content for all places is self-adjoint. -/
theorem power_self {w : World X W} {n : ℕ} (o : w.Good n) (N : X → (X × Pair → ℝ) → ℝ) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) {q : X × Pair → ℝ} (hq : q ∈ U X) (u v : W) : ⟪half (power w N S) q u, v⟫_ℂ = ⟪u, half (power w N S) q v⟫_ℂ := by
  refine real_self (fun u v => ?_) _ u v
  have a : ∀ x, ⟪(N x q • w.E x q) u, v⟫_ℂ = ⟪u, (N x q • w.E x q) v⟫_ℂ := fun x => real_self (o.self x q hq) _ u v
  have b : ∀ y, ⟪(S y q • w.P y q) u, v⟫_ℂ = ⟪u, (S y q • w.P y q) v⟫_ℂ := fun y => real_self (o.self' y q hq) _ u v
  simp only [power, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, inner_add_left, inner_add_right, sum_inner, inner_sum, a, b]

theorem power_is (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) (q : X × Pair → ℝ) : ∑ _ : Unit, (2 : ℝ) • (law w N S).energy q = power w N S q := by
  rw [Fintype.sum_unique]
  show (2 : ℝ) • ((1 / 2 : ℝ) • power w N S q) = _
  rw [smul_smul]
  norm_num

/-- A state that obeys the one equation in its usual form obeys it in the weak form in every compact part. -/
theorem one_weak [CompleteSpace W] {w : World X W} {n : ℕ} (o : w.Good n) {N : X → (X × Pair → ℝ) → ℝ} {S : X × Fin 3 → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X)) (sS : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (S y) (U X))
    {K : ℝ} {Ψ : (X × Pair → ℝ) → W} (so : Obeyed w N S K Ψ) {k : Set (X × Pair → ℝ)} (kc : IsCompact k) (kU : k ⊆ U X) : ContinuousOn Ψ (U X) ∧ Obeys (law w N S) K k Ψ := by
  obtain ⟨Ψ₁, Ψ₂, s⟩ := so
  exact ⟨s.cont, strong_weak U_open kc kU (all_fine o sN sS).fit s⟩

/-- **A start `z` that tells time**, if there is one equation for all places. As `Mostgravity.Good`, but only the one rule has to be true up to `δ`: the sum over the places of the lapse times Hamilton's rule and of the shift times the momentum rules. At a single place the rules may be broken by any amount. -/
structure Tells (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) (k₀ B : Set (X × Pair → ℝ)) (M₀ : X × Pair → X × Pair → ℂ) (δ T R η : ℝ)
    (q p : (X × Pair → ℝ) × (X × Pair → ℝ) → ℝ → X × Pair → ℝ) (M : (X × Pair → ℝ) × (X × Pair → ℝ) → ℝ → X × Pair → X × Pair → ℂ) (c : (X × Pair → ℝ) × (X × Pair → ℝ) → ℝ → ℂ) (A : (X × Pair → ℝ) × (X × Pair → ℝ) → ℝ → ℝ) (K : ℝ) (Ψ : (X × Pair → ℝ) → W) (z : (X × Pair → ℝ) × (X × Pair → ℝ)) : Prop where
  place : z.1 ∈ k₀
  one : |rule w N S z.2 z.1| ≤ δ
  history : Motion (w.law N S) T (q z) (p z)
  start : q z 0 = z.1 ∧ p z 0 = z.2
  inside : tube T R (q z) ⊆ B
  packet : Goes (twice w N S) T (q z) (p z) (M z) (c z) (A z)
  shape : M z 0 = M₀ ∧ c z 0 = 1 ∧ A z 0 = 0
  time : Schrodinger (fun s => power w N S (q z s)) T η (answer K R q p M c A Ψ z)

/-- `Lasts` and `Leaves` are opposites. -/
theorem lasts_or (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) (k : Set (X × Pair → ℝ)) (T b : ℝ) (z : (X × Pair → ℝ) × (X × Pair → ℝ)) : z ∈ Lasts (twice w N S) T k b ↔ ¬Leaves w N S k T b z := by
  rw [Leaves, not_not]
  constructor
  · rintro ⟨q, p, y, r⟩
    exact ⟨q, p, (same_motion w N S).mp y, r⟩
  · rintro ⟨q, p, y, r⟩
    exact ⟨q, p, (same_motion w N S).mpr y, r⟩

/-- **One equation for all places: every state, without any condition.** `w` are the equations of general relativity at every place, `N` is any lapse and `S` any shift. Only their sum has to be true for the state: the one equation for all places. Choose how large the momenta of the starts may be that are looked at (`ρ`), the time `T` and the share `ε`, and then the error `η`. For all `K` from some number on, and for every state that obeys the one equation: of the starts of any grid with metrics in `k₀` and momenta of at most `ρ`, those that neither tell time nor leave have together at most the weight `ε` times the state on `B`. -/
theorem one_every [CompleteSpace W] {w : World X W} {n : ℕ} (many : 3 * Fintype.card (X × Pair) ≤ 2 * n) (o : w.Good n) {N : X → (X × Pair → ℝ) → ℝ} {S : X × Fin 3 → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X)) (sS : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (S y) (U X))
    {k₀ k : Set (X × Pair → ℝ)} (hk₀ : IsCompact k₀) (hk : IsCompact k) (sub : k₀ ⊆ k) (within : k ⊆ U X) {M₀ : X × Pair → X × Pair → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : X × Pair → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R B, 0 < R ∧ IsCompact B ∧ B ⊆ U X ∧ ∀ ρ δ ε T b : ℝ, 0 ≤ ρ → 0 < δ → 0 < ε → 0 ≤ T →
      ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ : (X × Pair → ℝ) → W, Obeyed w N S K Ψ → ∀ (a₀ b₀ : X × Pair → ℝ) (F : Finset ((X × Pair → ℤ) × (X × Pair → ℤ))),
        (∀ x ∈ F, spot K a₀ x.1 ∈ k₀ ∧ ∑ i, push K R b₀ x.2 i ^ 2 ≤ ρ ^ 2 ∧ ¬Tells w N S k₀ B M₀ δ T R η q p M c A K Ψ (start K R a₀ b₀ x) ∧ ¬Leaves w N S k T b (start K R a₀ b₀ x)) →
          ∑ x ∈ F, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∫ q in B, ‖Ψ q‖ ^ 2 := by
  obtain ⟨R, B, R0, cB, BU, h⟩ := most_every (C := fun _ : Unit => law w N S) (N := fun _ _ => 2) U_open many (fun _ => weak_smooth U_open (all_fine o sN sS)) (fun _ q hq => power_self o N S hq) (fun _ => contDiffOn_const) hk₀ hk sub within even₀ wide
  refine ⟨R, B, R0, cB, BU, fun ρ δ ε T b ρ0 δ0 ε0 T0 => ?_⟩
  obtain ⟨q, p, M, c, A, good, be, h⟩ := h ρ δ ε T b ρ0 δ0 ε0 T0
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h η η0
  refine ⟨K₀, K1, fun K hK Ψ so a₀ b₀ F hF => ?_⟩
  obtain ⟨cΨ, ob⟩ := one_weak o sN sS so cB BU
  have h₁ := h K hK Ψ cΨ (fun _ => ob) a₀ b₀ F
  simp only [power_is] at h₁
  refine h₁ fun x hx => ⟨(hF x hx).1, (hF x hx).2.1, fun _ => (lasts_or ..).mpr (hF x hx).2.2.2, fun ⟨near, follows⟩ => (hF x hx).2.2.1 ?_⟩
  obtain ⟨m, g, t⟩ := good _ near
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := be _ near
  exact ⟨near.1.1, by rw [← law_ham]; exact near.1.2.2 (), (same_motion w N S).mp m, ⟨e₁, e₂⟩, t, g, ⟨e₃, e₄, e₅⟩, follows⟩

/-- **One equation for all places: the share of the starts that tell time.** As `Mostgravity.gravity_share`, for a state that obeys only the one equation for all places. Its momenta near `k₀` are at most `P` in the mean, and the whole of it on `B` is at most `Λ` times the whole of it on a set `Q` a little inside `k₀`. Then there is a time `T > 0`, and for every error `η` and all large `K` there are finitely many starts that tell time with a weight of at least `c₀ / (1 + ε)` times the state on `Q`. All starts with metrics in `k₀` that do not tell time have together at most the share `ε` of this weight. -/
theorem one_share [CompleteSpace W] {w : World X W} {n : ℕ} (many : 3 * Fintype.card (X × Pair) ≤ 2 * n) (o : w.Good n) {N : X → (X × Pair → ℝ) → ℝ} {S : X × Fin 3 → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X)) (sS : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (S y) (U X))
    {k₀ : Set (X × Pair → ℝ)} (hk₀ : IsCompact k₀) (within : k₀ ⊆ U X) {M₀ : X × Pair → X × Pair → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : X × Pair → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R B c₀, 0 < R ∧ IsCompact B ∧ B ⊆ U X ∧ Metric.cthickening R k₀ ⊆ B ∧ 0 < c₀ ∧ ∀ P Λ δ ε : ℝ, 0 ≤ Λ → 0 < δ → 0 < ε → ∃ T, 0 < T ∧
      ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (X × Pair → ℝ) → W) (Ψ₁ : X × Pair → (X × Pair → ℝ) → W), Obeyed w N S K Ψ → (∀ i, ContinuousOn (Ψ₁ i) (U X)) → (∀ i, SlopeOn (U X) (along i) Ψ (Ψ₁ i)) →
        ∑ i, ∫ q in Metric.cthickening R k₀, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ P ^ 2 * ∫ q in Metric.cthickening R k₀, ‖Ψ q‖ ^ 2 →
          ∀ Q : Set (X × Pair → ℝ), IsCompact Q → (∀ q ∈ Q, ∀ a, far (q - a) ≤ Fintype.card (X × Pair) / K → a ∈ k₀) → ∫ q in B, ‖Ψ q‖ ^ 2 ≤ Λ * ∫ q in Q, ‖Ψ q‖ ^ 2 → ∀ a₀ b₀ : X × Pair → ℝ,
            ∃ G : Finset ((X × Pair → ℤ) × (X × Pair → ℤ)), (∀ x ∈ G, Tells w N S k₀ B M₀ δ T R η q p M c A K Ψ (start K R a₀ b₀ x)) ∧ c₀ / (1 + ε) * ∫ q in Q, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) ∧
              ∀ F : Finset ((X × Pair → ℤ) × (X × Pair → ℤ)), (∀ x ∈ F, spot K a₀ x.1 ∈ k₀ ∧ ¬Tells w N S k₀ B M₀ δ T R η q p M c A K Ψ (start K R a₀ b₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) := by
  obtain ⟨R, B, c₀, R0, cB, BU, room, c0, h⟩ := most_follow (C := fun _ : Unit => law w N S) (N := fun _ _ => 2) U_open many (fun _ => weak_smooth U_open (all_fine o sN sS)) (fun _ q hq => power_self o N S hq) (fun _ => contDiffOn_const) hk₀ within even₀ wide
  refine ⟨R, B, c₀, R0, cB, BU, room, c0, fun P Λ δ ε Λ0 δ0 ε0 => ?_⟩
  obtain ⟨ρ, T, T0, q, p, M, c, A, good, be, h⟩ := h P δ (ε * c₀ / ((1 + ε) * (Λ + 1))) δ0 (by positivity)
  refine ⟨T, T0, q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h η η0
  refine ⟨K₀, K1, fun K hK Ψ Ψ₁ so cΨ₁ slope hP Q cQ inside near a₀ b₀ => ?_⟩
  obtain ⟨cΨ, ob⟩ := one_weak o sN sS so cB BU
  obtain ⟨h₁, h₂⟩ := h K hK Ψ Ψ₁ cΨ cΨ₁ slope (fun _ => ob) hP a₀ b₀
  simp only [power_is] at h₁ h₂
  have is : ∀ z ∈ Near (fun _ : Unit => law w N S) k₀ ρ δ, Schrodinger (fun s => power w N S (q z s)) T η (answer K R q p M c A Ψ z) → Tells w N S k₀ B M₀ δ T R η q p M c A K Ψ z := fun z near follows => by
    obtain ⟨m, g, t⟩ := good z near
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := be z near
    exact ⟨near.1, by rw [← law_ham]; exact near.2.2 (), (same_motion w N S).mp m, ⟨e₁, e₂⟩, t, g, ⟨e₃, e₄, e₅⟩, follows⟩
  obtain ⟨G, hG, sum⟩ := h₂ Q cQ inside
  have q0 : 0 ≤ ∫ q in Q, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  have h₃ := fun (F : Finset ((X × Pair → ℤ) × (X × Pair → ℤ))) hF => h₁ F hF
  exact ⟨G, fun x hx => is _ (hG x hx).1 (hG x hx).2, (shares (f := 0) c0 ε0 Λ0 q0 near (by simpa using h₁ ∅ (by simp)) sum).1,
    fun F hF => (shares c0 ε0 Λ0 q0 near (h₃ F fun x hx => ⟨(hF x hx).1, fun b => (hF x hx).2 (is _ b.1 b.2)⟩) sum).2⟩

omit [Fintype X] in
/-- The slopes of a state on an open set are the same, whatever equation they were given for. -/
theorem same_slopes {U : Set (X × Pair → ℝ)} (Uo : IsOpen U) {Ψ : (X × Pair → ℝ) → W} {Ψ₁ Φ₁ : X × Pair → (X × Pair → ℝ) → W} {Ψ₂ Φ₂ : X × Pair → X × Pair → (X × Pair → ℝ) → W}
    (a : ∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)) (a' : ∀ i j, SlopeOn U (along j) (Ψ₁ i) (Ψ₂ i j)) (b : ∀ i, SlopeOn U (along i) Ψ (Φ₁ i)) (b' : ∀ i j, SlopeOn U (along j) (Φ₁ i) (Φ₂ i j)) :
    ∀ q ∈ U, (∀ i, Φ₁ i q = Ψ₁ i q) ∧ ∀ i j, Φ₂ i j q = Ψ₂ i j q := by
  have one : ∀ q ∈ U, ∀ i, Φ₁ i q = Ψ₁ i q := fun q hq i => (b i q hq).unique (a i q hq)
  refine fun q hq => ⟨one q hq, fun i j => (b' i j q hq).unique ((a' i j q hq).congr_of_eventuallyEq ?_)⟩
  have c : Filter.Tendsto (fun t : ℝ => q + t • along j) (𝓝 0) (𝓝 q) := by
    have : Continuous fun t : ℝ => q + t • (along j : X × Pair → ℝ) := by fun_prop
    simpa using this.tendsto 0
  exact (c.eventually (Uo.mem_nhds hq)).mono fun t ht => one _ ht i

/-- One equation, multiplied with a number `N`. -/
theorem scaled {k N r d v : ℂ} {k' : ℂ} {a b c u e : W} (h : k ^ 2 • a + k' • b + k ^ 2 • c + (k ^ 2 * r + Complex.I * k * d) • u = v • u + (2 * k) • e) :
    k ^ 2 • (N • a) + k' • (N • b) + k ^ 2 • (N • c) + (k ^ 2 * (N * r) + Complex.I * k * (N * d)) • u = (N * v) • u + (2 * k) • (N • e) := by
  have h := congrArg (fun w => N • w) h
  simp only [smul_add, smul_smul] at h ⊢
  convert h using 2 <;> ring_nf

/-- **A state that obeys the equations of all places obeys the one equation** for every lapse and every shift. So the one equation asks less. -/
theorem obeyed_one [Nonempty X] {w : World X W} {N : X → (X × Pair → ℝ) → ℝ} {S : X × Fin 3 → (X × Pair → ℝ) → ℝ} {K : ℝ} {Ψ : (X × Pair → ℝ) → W} (so : w.Obeyed K Ψ) : Obeyed w N S K Ψ := by
  obtain ⟨Ψ₁, Ψ₂, s⟩ := so.energy (Classical.arbitrary X)
  refine ⟨Ψ₁, Ψ₂, s.cont, s.cont₁, s.cont₂, s.slope, s.slope₁, fun q hq => ?_⟩
  have E₁ : ∀ x, (K : ℂ)⁻¹ ^ 2 • ((N x q : ℂ) • ∑ i, ∑ j, (dewitt x q i j : ℂ) • Ψ₂ i j q) + (K : ℂ)⁻¹ ^ 2 • ((N x q : ℂ) • ∑ i, (w.a x q i : ℂ) • Ψ₁ i q)
      + ((K : ℂ)⁻¹ ^ 2 * (N x q * w.r x q) + Complex.I * (K : ℂ)⁻¹ * (N x q * w.d x q)) • Ψ q = ((N x q : ℂ) * pot w.Λ (w.R x) x q) • Ψ q + (2 * (K : ℂ)⁻¹) • ((N x q : ℂ) • half (w.E x) q (Ψ q)) := fun x => by
    obtain ⟨Φ₁, Φ₂, f⟩ := so.energy x
    obtain ⟨e₁, e₂⟩ := same_slopes U_open s.slope s.slope₁ f.slope f.slope₁ q hq
    have := scaled (N := (N x q : ℂ)) (f.equation q hq)
    simpa only [e₁, e₂, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, smul_zero, add_zero] using this
  have E₂ : ∀ y, (2 * Complex.I * (K : ℂ)⁻¹) • ((S y q : ℂ) • ∑ i, (w.β y q i : ℂ) • Ψ₁ i q) + (Complex.I * (K : ℂ)⁻¹ * (S y q * w.δ y q)) • Ψ q = (2 * (K : ℂ)⁻¹) • ((S y q : ℂ) • half (w.P y) q (Ψ q)) := fun y => by
    obtain ⟨Φ₁, Φ₂, f⟩ := so.push y
    obtain ⟨e₁, e₂⟩ := same_slopes U_open s.slope s.slope₁ f.slope f.slope₁ q hq
    have := scaled (N := (S y q : ℂ)) (f.equation q hq)
    simpa only [e₁, e₂, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, smul_zero, mul_zero, zero_add, add_zero] using this
  have sum := congrArg₂ (· + ·) (Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => E₁ x) (Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => E₂ y)
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul, ← Finset.mul_sum] at sum
  have g₁ : ∑ i, ∑ j, (metric N q i j : ℂ) • Ψ₂ i j q = ∑ x, (N x q : ℂ) • ∑ i, ∑ j, (dewitt x q i j : ℂ) • Ψ₂ i j q := by
    simp only [metric, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
    rw [Finset.sum_comm (s := Finset.univ (α := X))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have g₂ : ∑ i, (drift w S q i : ℂ) • Ψ₁ i q = ∑ y, (S y q : ℂ) • ∑ i, (w.β y q i : ℂ) • Ψ₁ i q := by
    simp only [drift, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  have g₃ : ∑ i, (single w N q i : ℂ) • Ψ₁ i q = ∑ x, (N x q : ℂ) • ∑ i, (w.a x q i : ℂ) • Ψ₁ i q := by
    simp only [single, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  have g₄ : half (power w N S) q (Ψ q) = ∑ x, (N x q : ℂ) • half (w.E x) q (Ψ q) + ∑ y, (S y q : ℂ) • half (w.P y) q (Ψ q) := by
    simp only [half, power, smul_add, Finset.smul_sum, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, Complex.coe_smul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [g₁, g₂, g₃, g₄]
  simp only [rest, loss, bend, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add]
  have l : ∀ {k : ℂ} {a b c u e f : W} {r d d' v : ℂ}, (k ^ 2 • a + k ^ 2 • c + (k ^ 2 * r + Complex.I * k * d) • u) + ((2 * Complex.I * k) • b + (Complex.I * k * d') • u) = (v • u + (2 * k) • e) + (2 * k) • f →
      k ^ 2 • a + (2 * Complex.I * k) • b + k ^ 2 • c + (k ^ 2 * r + Complex.I * k * (d + d')) • u = v • u + (2 * k) • (e + f) := fun {k a b c u e f r d d' v} h => by
    rw [smul_add, ← add_assoc, ← h, mul_add, add_smul, add_smul, add_smul]
    abel
  exact l sum

#print axioms all_fine
#print axioms law_ham
#print axioms same_motion
#print axioms power_self
#print axioms power_is
#print axioms one_weak
#print axioms lasts_or
#print axioms one_every
#print axioms one_share
#print axioms same_slopes
#print axioms scaled
#print axioms obeyed_one
end Onelapse
