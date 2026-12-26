import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/- The table of commutators is forced. The constraints form a space G with
   commutators. The idle ones turn the ways in which readings differ into
   each other as the moves that keep a quadratic form do. Nothing is
   assumed about the commutator of two constraints that interact. -/
namespace Table
open Finset

variable {K G ι : Type*} [Field K] [AddCommGroup G] [Module K G] [Fintype ι] [DecidableEq ι]

/-- The laws of a commutator. -/
structure Laws (b : G →ₗ[K] G →ₗ[K] G) : Prop where
  self : ∀ x, b x x = 0
  jacobi : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z)

theorem Laws.swap {b : G →ₗ[K] G →ₗ[K] G} (B : Laws b) (x y : G) : b x y = - b y x := by
  have := B.self (x + y)
  simp only [map_add, LinearMap.add_apply, B.self, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_right this

/-- One if r = i, and zero otherwise. -/
def δ (r i : ι) : K := if r = i then 1 else 0
/-- The number η j if j = k, and zero otherwise. -/
def d (η : ι → K) (j k : ι) : K := η j * δ j k

/-- The move that turns the directions i and j into each other and keeps the
    quadratic form with the numbers η. -/
def turn (η : ι → K) (i j : ι) (v : ι → K) : ι → K :=
  fun r => δ r i * (η j * v j) - δ r j * (η i * v i)

omit [Fintype ι] in
theorem δ_symm (j k : ι) : (δ k j : K) = δ j k := by
  unfold δ; exact if_congr eq_comm rfl rfl
omit [Fintype ι] in
theorem d_symm (η : ι → K) (j k : ι) : d η k j = d η j k := by
  unfold d δ
  by_cases h : j = k
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]; ring
omit [Fintype ι] in
/-- What a turn does to one coordinate. -/
theorem low (η : ι → K) (i j r : ι) (v : ι → K) :
    η r * turn η i j v r = d η r i * (η j * v j) - d η r j * (η i * v i) := by
  unfold turn d; ring

/-- What is known about the constraints. `see x` is the way in which the
    constraint x changes a reading. It is zero for the idle constraints. -/
structure Pattern (b : G →ₗ[K] G →ₗ[K] G) (see : G →ₗ[K] (ι → K)) (η : ι → K) (l : ι → ι → G) : Prop where
  laws : Laws b
  onto : Function.Surjective see
  unit : ∀ i, η i * η i = 1
  idle : ∀ i j, see (l i j) = 0
  turns : ∀ i j x, see (b (l i j) x) = turn η i j (see x)
  all : ∀ h, see h = 0 → h ∈ Submodule.span K (Set.range fun p : ι × ι => l p.1 p.2)
  hidden : ∀ h, see h = 0 → (∀ x, see (b h x) = 0) → h = 0

variable {b : G →ₗ[K] G →ₗ[K] G} {see : G →ₗ[K] (ι → K)} {η : ι → K} {l : ι → ι → G}

/-! ## The commutators of idle constraints -/

omit [Fintype ι] in
theorem Pattern.anti (P : Pattern b see η l) (i j : ι) : l i j = - l j i := by
  refine eq_neg_of_add_eq_zero_left (P.hidden _ (by simp [P.idle]) fun x => ?_)
  rw [map_add, LinearMap.add_apply, map_add, P.turns, P.turns]
  funext r; simp only [turn, Pi.add_apply, Pi.zero_apply]; ring

omit [Fintype ι] in
theorem Pattern.table (P : Pattern b see η l) (i j k m : ι) : b (l i j) (l k m) =
    d η j k • l i m - d η i k • l j m - d η j m • l i k + d η i m • l j k := by
  refine sub_eq_zero.mp (P.hidden _ ?_ fun x => ?_)
  · have : see (b (l i j) (l k m)) = 0 := by
      rw [P.turns, P.idle]; funext r; simp [turn]
    simp [this, P.idle]
  · have e : b (b (l i j) (l k m)) x = b (l i j) (b (l k m) x) - b (l k m) (b (l i j) x) := by
      rw [P.laws.jacobi (l i j)]; abel
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, e,
      P.turns]
    funext r
    have two : ∀ i j k m : ι, turn η i j (turn η k m (see x)) r =
        δ r i * (d η j k * (η m * see x m) - d η j m * (η k * see x k)) -
          δ r j * (d η i k * (η m * see x m) - d η i m * (η k * see x k)) := fun i j k m => by
      rw [← low, ← low]; rfl
    simp only [two, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    rw [d_symm η i m, d_symm η j m, d_symm η i k, d_symm η j k]
    simp only [turn]; ring

/-! ## An operator that tells idle constraints from the others -/

theorem sum_δ (i : ι) (f : ι → G) : ∑ r, (δ r i : K) • f r = f i := by
  simp [δ, Finset.sum_ite_eq']
theorem sum_δ' (i : ι) (f : ι → G) : ∑ r, (δ i r : K) • f r = f i := by
  simp [δ, Finset.sum_ite_eq]

variable (b η l) in
/-- Twice the sum of the squares of all turns. -/
def square : G →ₗ[K] G := ∑ i, ∑ j, (η i * η j) • (b (l i j) ∘ₗ b (l i j))

omit [DecidableEq ι] in
theorem square_apply (x : G) : square b η l x = ∑ i, ∑ j, (η i * η j) • b (l i j) (b (l i j) x) := by
  simp [square, LinearMap.sum_apply]

/-- On the ways in which readings differ. -/
theorem Pattern.square_see (P : Pattern b see η l) (x : G) :
    see (square b η l x) = (-2 * ((Fintype.card ι : K) - 1)) • see x := by
  funext r
  have one := P.unit
  have term : ∀ i j, (η i * η j) * turn η i j (turn η i j (see x)) r =
      2 * (δ i j * (δ r i * see x r)) - δ r i * see x r - δ r j * see x r := fun i j => by
    unfold turn δ
    by_cases h1 : r = i
    · subst h1
      by_cases h2 : r = j
      · subst h2; simp; ring
      · simp [h2, Ne.symm h2]; linear_combination (see x r * (η j * η j)) * one r + see x r * one j
    · by_cases h2 : r = j
      · subst h2; simp [h1, Ne.symm h1]; linear_combination (see x r * (η r * η r)) * one i + see x r * one r
      · simp [h1, h2]
  rw [square_apply]
  simp only [map_sum, map_smul, P.turns, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, term]
  have s1 : ∀ (i : ι) (c : K), ∑ j, δ i j * c = c := fun i c => by simp [δ]
  have s2 : ∀ (i : ι) (c : K), ∑ j : ι, δ r i * c = Fintype.card ι * (δ r i * c) := fun i c => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, s1, s2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem Pattern.pick (P : Pattern b see η l) (m : ι) (f : ι → G) :
    ∑ i, η i • (d η m i • f i) = f m := by
  rw [← sum_δ' (K := K) m f]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]; congr 1
  unfold d δ
  split_ifs with h
  · subst h; rw [mul_one]; exact P.unit m
  · ring

theorem Pattern.pick1 (P : Pattern b see η l) (m : ι) (f : ι → ι → G) :
    ∑ i, ∑ j, (η i * η j) • (d η m i • f i j) = ∑ j, η j • f m j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← P.pick m fun i => η j • f i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul, smul_smul]; congr 1; ring

theorem Pattern.pick2 (P : Pattern b see η l) (m : ι) (f : ι → ι → G) :
    ∑ i, ∑ j, (η i * η j) • (d η m j • f i j) = ∑ i, η i • f i m := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← P.pick m fun j => η i • f i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, smul_smul, smul_smul]; congr 1; ring

omit [Fintype ι] in
theorem Pattern.same (P : Pattern b see η l) (i : ι) : l i i = 0 :=
  P.hidden _ (P.idle i i) fun x => by rw [P.turns]; funext r; simp [turn]

/-- The operator commutes with every turn. -/
theorem Pattern.square_comm (P : Pattern b see η l) (k m : ι) (x : G) :
    b (l k m) (square b η l x) = square b η l (b (l k m) x) := by
  let R : ι → ι → G := fun k m => ∑ j, η j • b (l k j) (b (l m j) x)
  have step : ∀ i j, b (l k m) (b (l i j) (b (l i j) x)) = b (b (l k m) (l i j)) (b (l i j) x) +
      b (l i j) (b (b (l k m) (l i j)) x) + b (l i j) (b (l i j) (b (l k m) x)) := fun i j => by
    rw [P.laws.jacobi (l k m) (l i j), P.laws.jacobi (l k m) (l i j) x, map_add]; abel
  have turnR : ∀ k m, ∑ i, η i • b (l k i) (b (l i m) x) = - R k m := fun k m => by
    simp only [R, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [P.anti i m]; simp
  have turnL : ∀ k m, ∑ i, η i • b (l i k) (b (l m i) x) = - R k m := fun k m => by
    simp only [R, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [P.anti i k]; simp
  have first : ∑ i, ∑ j, (η i * η j) • b (b (l k m) (l i j)) (b (l i j) x) = (2 : K) • (R k m - R m k) := by
    simp only [P.table, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [P.pick1 m fun i j => b (l k j) (b (l i j) x), P.pick1 k fun i j => b (l m j) (b (l i j) x),
      P.pick2 m fun i j => b (l k i) (b (l i j) x), P.pick2 k fun i j => b (l m i) (b (l i j) x), turnR, turnR]
    show R k m - R m k - - R k m + - R m k = _
    module
  have second : ∑ i, ∑ j, (η i * η j) • b (l i j) (b (b (l k m) (l i j)) x) = (2 : K) • (R m k - R k m) := by
    simp only [P.table, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [P.pick1 m fun i j => b (l i j) (b (l k j) x), P.pick1 k fun i j => b (l i j) (b (l m j) x),
      P.pick2 m fun i j => b (l i j) (b (l k i) x), P.pick2 k fun i j => b (l i j) (b (l m i) x), turnL, turnL]
    show R m k - R k m - - R m k + - R k m = _
    module
  rw [square_apply, square_apply]
  simp only [map_sum, map_smul, step, smul_add, Finset.sum_add_distrib]
  rw [first, second]
  module

/-- The operator on the idle constraints. -/
theorem Pattern.square_idle (P : Pattern b see η l) (h : G) (hh : see h = 0) :
    square b η l h = (-4 * ((Fintype.card ι : K) - 2)) • h := by
  have Q : ∀ k m, ∑ i, η i • b (l i k) (l i m) = (2 - (Fintype.card ι : K)) • l k m := fun k m => by
    have : ∀ i, η i • b (l i k) (l i m) =
        η i • (d η k i • l i m) - l k m + η i • (d η m i • l k i) := fun i => by
      rw [P.table, P.same, smul_zero, sub_zero, d_symm η m i, smul_add, smul_sub]
      congr 2
      rw [smul_smul, d, δ, if_pos rfl, mul_one, P.unit, one_smul]
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, P.pick k fun i => l i m,
      P.pick m fun i => l k i, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K]
    module
  have turnQ : ∀ k m, ∑ i, η i • b (l k i) (l i m) = - ((2 - (Fintype.card ι : K)) • l k m) := fun k m => by
    rw [← Q, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [P.anti k i]; simp
  have on : ∀ k m, square b η l (l k m) = (-4 * ((Fintype.card ι : K) - 2)) • l k m := fun k m => by
    rw [square_apply]
    have e : ∀ i j, b (l i j) (b (l i j) (l k m)) = d η k j • b (l i j) (l i m) - d η k i • b (l i j) (l j m) -
        d η m j • b (l i j) (l i k) + d η m i • b (l i j) (l j k) := fun i j => by
      rw [P.table i j k m, d_symm η k j, d_symm η k i, d_symm η m j, d_symm η m i]
      simp only [map_add, map_sub, map_smul]
    simp only [e, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [P.pick2 k fun i j => b (l i j) (l i m), P.pick1 k fun i j => b (l i j) (l j m),
      P.pick2 m fun i j => b (l i j) (l i k), P.pick1 m fun i j => b (l i j) (l j k), Q, Q, turnQ, turnQ,
      P.anti m k]
    module
  have := LinearMap.eqOn_span (f := square b η l)
    (g := (-4 * ((Fintype.card ι : K) - 2)) • LinearMap.id) (by rintro _ ⟨p, rfl⟩; exact on p.1 p.2)
    (P.all h hh)
  simpa using this

/-! ## The other constraints -/

theorem fresh (s : Finset ι) (h : s.card < Fintype.card ι) : ∃ k, k ∉ s := by
  by_contra all
  push_neg at all
  rw [Finset.eq_univ_iff_forall.mpr all, Finset.card_univ] at h
  exact lt_irrefl _ h

/-- With four directions or more, the constraints that interact can be
    chosen so that the idle ones turn them into each other exactly. -/
theorem Pattern.choose [CharZero K] (P : Pattern b see η l) (four : 4 ≤ Fintype.card ι) :
    ∃ p : ι → G, (∀ k, see (p k) = fun r => δ r k) ∧
      ∀ i j k, b (l i j) (p k) = d η j k • p i - d η i k • p j := by
  choose x hx using fun k : ι => P.onto (fun r => δ r k)
  let c : K := Fintype.card ι
  have c3 : 2 * (c - 3) ≠ 0 := by
    refine mul_ne_zero two_ne_zero (sub_ne_zero.mpr fun e => ?_)
    have : Fintype.card ι = 3 := by
      have e : (Fintype.card ι : K) = 3 := e
      exact_mod_cast e
    omega
  let F : G →ₗ[K] G := (2 * (c - 3))⁻¹ • (square b η l + (4 * (c - 2)) • LinearMap.id)
  have F0 : ∀ h, see h = 0 → F h = 0 := fun h hh => by
    show (2 * (c - 3))⁻¹ • (square b η l h + (4 * (c - 2)) • h) = 0
    rw [P.square_idle h hh, ← add_smul]
    rw [show -4 * (c - 2) + 4 * (c - 2) = 0 by ring, zero_smul, smul_zero]
  have F1 : ∀ y, see (F y) = see y := fun y => by
    show see ((2 * (c - 3))⁻¹ • (square b η l y + (4 * (c - 2)) • y)) = see y
    rw [map_smul, map_add, map_smul, P.square_see, ← add_smul, smul_smul]
    rw [show (2 * (c - 3))⁻¹ * (-2 * (c - 1) + 4 * (c - 2)) = 1 by
      rw [show -2 * (c - 1) + 4 * (c - 2) = 2 * (c - 3) by ring, inv_mul_cancel₀ c3], one_smul]
  have F2 : ∀ i j y, b (l i j) (F y) = F (b (l i j) y) := fun i j y => by
    show b (l i j) ((2 * (c - 3))⁻¹ • (square b η l y + (4 * (c - 2)) • y)) =
      (2 * (c - 3))⁻¹ • (square b η l (b (l i j) y) + (4 * (c - 2)) • b (l i j) y)
    rw [map_smul, map_add, map_smul, P.square_comm]
  refine ⟨fun k => F (x k), fun k => by rw [F1, hx], fun i j k => ?_⟩
  rw [F2, ← map_smul, ← map_smul, ← map_sub, ← sub_eq_zero, ← map_sub]
  refine F0 _ ?_
  rw [map_sub, map_sub, map_smul, map_smul, P.turns, hx, hx, hx]
  funext r
  simp only [turn, d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  ring

omit [Fintype ι] in
theorem d_ne {i j : ι} (h : i ≠ j) : d η i j = 0 := by simp [d, δ, h]
omit [Fintype ι] in
theorem d_self (i : ι) : d η i i = η i := by simp [d, δ]
omit [Fintype ι] in
theorem Pattern.ne (P : Pattern b see η l) (i : ι) : η i ≠ 0 := fun e => by
  have := P.unit i
  rw [e, zero_mul] at this; exact zero_ne_one this

omit [Fintype ι] in
/-- Two idle constraints have an idle commutator. -/
theorem Pattern.idle_idle (P : Pattern b see η l) {h z : G} (hh : see h = 0) (hz : see z = 0) :
    see (b h z) = 0 := by
  have := LinearMap.eqOn_span (f := see ∘ₗ b.flip z) (g := 0) (by
    rintro _ ⟨p, rfl⟩
    show see (b (l p.1 p.2) z) = 0
    rw [P.turns, hz]; funext r; simp [turn]) (P.all h hh)
  exact this

/-- An idle constraint that does nothing to the chosen constraints is zero. -/
theorem Pattern.nothing (P : Pattern b see η l) {p : ι → G} (see_p : ∀ k, see (p k) = fun r => δ r k)
    {h : G} (hh : see h = 0) (z : ∀ k, see (b h (p k)) = 0) : h = 0 := by
  refine P.hidden h hh fun x => ?_
  have e : see (x - ∑ k, see x k • p k) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    funext r
    simp [see_p, δ, Finset.sum_apply]
  have := P.idle_idle hh e
  rw [map_sub, map_sub, map_sum, map_sum] at this
  simpa [z] using this

omit [Fintype ι] in
/-- Idle constraints keep the quadratic form. -/
theorem Pattern.skew (P : Pattern b see η l) {p : ι → G} (see_p : ∀ k, see (p k) = fun r => δ r k)
    {h : G} (hh : see h = 0) (r k : ι) :
    see (b h (p k)) r * η k = - (see (b h (p r)) k * η r) := by
  let f : ι → ι → G →ₗ[K] K := fun r k => η k • (LinearMap.proj r ∘ₗ see ∘ₗ b.flip (p k))
  have := LinearMap.eqOn_span (f := f r k) (g := - f k r) (by
    rintro _ ⟨q, rfl⟩
    show η k * see (b (l q.1 q.2) (p k)) r = - (η r * see (b (l q.1 q.2) (p r)) k)
    rw [P.turns, P.turns, see_p, see_p]
    have u : ∀ i j, δ i j * (η i * η j) = (δ i j : K) := fun i j => by
      unfold δ
      split_ifs with e
      · subst e; rw [P.unit, one_mul]
      · ring
    simp only [turn]
    rw [δ_symm q.1 r, δ_symm q.2 r, δ_symm q.2 k, δ_symm q.1 k]
    linear_combination δ q.1 r * u q.2 k - δ q.2 r * u q.1 k + δ q.1 k * u q.2 r - δ q.2 k * u q.1 r) (P.all h hh)
  have : η k * see (b h (p k)) r = - (η r * see (b h (p r)) k) := this
  linear_combination this

/-- **The table of commutators is forced.** With four directions or more the
    commutators of all constraints are known up to one number Λ. -/
theorem Pattern.forced [CharZero K] (P : Pattern b see η l) (four : 4 ≤ Fintype.card ι) :
    ∃ (p : ι → G) (Λ : K), (∀ k, see (p k) = fun r => δ r k) ∧
      (∀ i j k, b (l i j) (p k) = d η j k • p i - d η i k • p j) ∧ ∀ i j, b (p i) (p j) = Λ • l i j := by
  obtain ⟨p, see_p, lp⟩ := P.choose four
  have new : ∀ s : Finset ι, s.card ≤ 3 → ∃ k, k ∉ s := fun s hs => fresh s (by omega)
  have two : ∀ i j : ι, ({i, j} : Finset ι).card ≤ 3 := fun i j => Finset.card_le_two.trans (by omega)
  have three : ∀ i j k : ι, ({i, j, k} : Finset ι).card ≤ 3 := fun i j k => Finset.card_le_three
  -- how turns act on the commutator of p i and p j
  have far : ∀ i j k m, k ≠ i → k ≠ j → m ≠ i → m ≠ j → b (l k m) (b (p i) (p j)) = 0 :=
    fun i j k m h1 h2 h3 h4 => by
      rw [P.laws.jacobi, lp, lp, d_ne h1, d_ne h2, d_ne h3, d_ne h4]; simp
  have near : ∀ i j k, k ≠ i → k ≠ j → i ≠ j → b (l i k) (b (p i) (p j)) = (-η i) • b (p k) (p j) :=
    fun i j k h1 h2 h3 => by
      rw [P.laws.jacobi, lp, lp, d_ne h1, d_ne h2, d_ne h3, d_self]; simp
  -- the commutator is idle
  have w1 : ∀ i j k, k ≠ i → k ≠ j → see (b (p i) (p j)) k = 0 := fun i j k h1 h2 => by
    obtain ⟨m, hm⟩ := new {i, j, k} (three i j k)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have := congrFun (congrArg see (far i j m k hm.1 hm.2.1 h1 h2)) m
    rw [P.turns] at this
    simpa [turn, δ, hm.2.2, P.ne k] using this
  have w2 : ∀ k j, k ≠ j → see (b (p k) (p j)) j = 0 := fun k j h => by
    obtain ⟨i, hi⟩ := new {k, j} (two k j)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have := congrFun (congrArg see (near i j k (Ne.symm hi.1) h hi.2)) j
    rw [P.turns, map_smul] at this
    simpa [turn, δ, Ne.symm h, Ne.symm hi.2, P.ne i] using this
  have idle : ∀ i j, see (b (p i) (p j)) = 0 := fun i j => by
    by_cases h : i = j
    · subst h; rw [P.laws.self, map_zero]
    · funext r
      by_cases h1 : r = j
      · subst h1; exact w2 i r h
      · by_cases h2 : r = i
        · subst h2
          rw [P.laws.swap, map_neg, Pi.neg_apply, w2 j r (Ne.symm h)]; simp
        · exact w1 i j r h2 h1
  -- what it does to the third direction
  have act : ∀ h x y, b (b h x) y = b h (b x y) - b x (b h y) := fun h x y => by
    rw [P.laws.jacobi h x y]; abel
  have cyc : ∀ i j k r, i ≠ j → j ≠ k → i ≠ k → r ≠ i → r ≠ k →
      see (b (b (p j) (p k)) (p i)) r = see (b (b (p i) (p j)) (p k)) r := fun i j k r h1 h2 h3 h4 h5 => by
    have e := congrArg (fun y => see (b y (p i)) r) (near i j k (Ne.symm h3) (Ne.symm h2) h1)
    simp only [act (l i k)] at e
    rw [lp, d_ne (Ne.symm h3), d_self, map_sub, P.turns, P.laws.swap (p k)] at e
    simp only [turn, δ, h4, h5, if_false, zero_smul, zero_sub, map_neg, map_smul, LinearMap.neg_apply,
      LinearMap.smul_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, zero_mul, sub_zero,
      neg_mul, mul_neg, neg_neg, sub_neg_eq_add] at e
    exact (mul_left_cancel₀ (P.ne i) (by linear_combination e)).symm
  have out : ∀ i j k r, i ≠ j → j ≠ k → i ≠ k → r ≠ i → r ≠ j → r ≠ k →
      see (b (b (p i) (p j)) (p k)) r = 0 := fun i j k r h1 h2 h3 h4 h5 h6 => by
    have J := P.laws.jacobi (p i) (p j) (p k)
    rw [P.laws.swap (p i) (b (p j) (p k)), show b (p j) (b (p i) (p k)) = b (b (p k) (p i)) (p j) by
      rw [P.laws.swap (p j), P.laws.swap (p i) (p k)]; simp] at J
    have J := congrFun (congrArg see J) r
    simp only [map_neg, map_add, Pi.add_apply, Pi.neg_apply] at J
    have a := cyc i j k r h1 h2 h3 h4 h6
    have a' := cyc j k i r h2 (Ne.symm h3) (Ne.symm h1) h5 h4
    have : (3 : K) * see (b (b (p i) (p j)) (p k)) r = 0 := by linear_combination (-1 : K) * J - 2 * a - a'
    exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast (Nat.cast_ne_zero (R := K)).mpr (show (3 : ℕ) ≠ 0 by omega))
  have back : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → ∀ v, v = i ∨ v = j → see (b (b (p i) (p j)) (p v)) k = 0 :=
    fun i j k h1 h2 h3 v hv => by
      obtain ⟨m, hm⟩ := new {i, j, k} (three i j k)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      have vk : v ≠ k := by rcases hv with rfl | rfl <;> [exact Ne.symm h2; exact Ne.symm h3]
      have vm : v ≠ m := by rcases hv with rfl | rfl <;> [exact Ne.symm hm.1; exact Ne.symm hm.2.1]
      have e := congrArg (fun y => see (b y (p v)) m) (far i j m k hm.1 hm.2.1 h2 h3)
      simp only [act (l m k)] at e
      rw [lp, d_ne (Ne.symm vk), d_ne (Ne.symm vm), map_sub, P.turns] at e
      simpa [turn, δ, hm.2.2, P.ne k] using e
  have diag : ∀ i j k, see (b (b (p i) (p j)) (p k)) k = 0 := fun i j k => by
    have e := P.skew see_p (idle i j) k k
    have : (2 * η k) * see (b (b (p i) (p j)) (p k)) k = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero (P.ne k))
  -- so it is a multiple of the turn
  let Λ : ι → ι → K := fun i j => see (b (b (p i) (p j)) (p j)) i * η j
  have form : ∀ i j, i ≠ j → b (p i) (p j) = Λ i j • l i j := fun i j h => by
    refine sub_eq_zero.mp (P.nothing see_p (by rw [map_sub, map_smul, idle, P.idle]; simp) fun k => ?_)
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, lp]
    funext r
    simp only [map_sub, map_smul, see_p, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    by_cases ki : k = i
    · subst ki
      rw [d_ne (Ne.symm h), d_self]
      by_cases r1 : r = j
      · subst r1
        have sk := P.skew see_p (idle k r) r k
        simp only [δ, Ne.symm h, if_true, if_false, Λ]
        have := P.unit k
        refine mul_right_cancel₀ (P.ne k) ?_
        linear_combination sk + see (b (b (p k) (p r)) (p r)) k * η r * this
      · by_cases r2 : r = k
        · subst r2; rw [diag]; simp [δ, h]
        · rw [back k j r h r2 r1 k (Or.inl rfl)]; simp [δ, r1]
    · by_cases kj : k = j
      · subst kj
        rw [d_ne h, d_self]
        by_cases r1 : r = i
        · subst r1
          simp only [δ, if_true, Λ]
          linear_combination - see (b (b (p r) (p k)) (p k)) r * P.unit k
        · by_cases r2 : r = k
          · subst r2; rw [diag]; simp [δ, r1]
          · rw [back i k r h r1 r2 k (Or.inr rfl)]; simp [δ, r1]
      · rw [d_ne (Ne.symm ki), d_ne (Ne.symm kj)]
        by_cases r1 : r = i ∨ r = j
        · have sk := P.skew see_p (idle i j) r k
          rw [back i j k h ki kj r r1, zero_mul, neg_zero] at sk
          rw [(mul_eq_zero.mp sk).resolve_right (P.ne k)]; simp
        · push_neg at r1
          by_cases r2 : r = k
          · subst r2; rw [diag]; simp
          · rw [out i j k r h (Ne.symm kj) (Ne.symm ki) r1.1 r1.2 r2]; simp
  -- with the same number for all
  have step : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → Λ j k = Λ i j := fun i j k h1 h2 h3 => by
    have e := near i j k (Ne.symm h3) (Ne.symm h2) h1
    rw [form i j h1, map_smul, P.table, d_ne h1, d_ne (Ne.symm h3), d_self, d_ne (Ne.symm h2), P.laws.swap (p k),
      form j k h2] at e
    have e := congrFun (congrArg (fun y => see (b y (p k))) e) j
    simp only [map_add, map_sub, map_smul, map_neg, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.neg_apply, lp, d_self, d_ne h2, see_p, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      smul_eq_mul, zero_mul, P.anti k j, δ, h2, if_true, if_false] at e
    refine mul_left_cancel₀ (mul_ne_zero (P.ne i) (P.ne k)) ?_
    linear_combination -e
  have flip : ∀ i j, i ≠ j → Λ j i = Λ i j := fun i j h => by
    obtain ⟨k, hk⟩ := new {i, j} (two i j)
    obtain ⟨m, hm⟩ := new {i, j, k} (three i j k)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hm
    rw [step m j i hm.2.1 (Ne.symm h) hm.1, step k m j (Ne.symm hm.2.2) hm.2.1 hk.2,
      step j k m (Ne.symm hk.2) (Ne.symm hm.2.2) (Ne.symm hm.2.1), step i j k h (Ne.symm hk.2) (Ne.symm hk.1)]
  have share : ∀ i j k, i ≠ j → i ≠ k → Λ i j = Λ i k := fun i j k h1 h2 => by
    by_cases h3 : j = k
    · rw [h3]
    · rw [step j i k (Ne.symm h1) h2 h3, flip i j h1]
  have all : ∀ i j a c, i ≠ j → a ≠ c → Λ i j = Λ a c := fun i j a c h1 h2 => by
    by_cases h3 : i = a
    · subst h3; exact share i j c h1 h2
    · rw [share i j a h1 h3, ← flip i a h3]; exact share a i c (Ne.symm h3) h2
  obtain ⟨i₀, _⟩ := new ∅ (by simp)
  obtain ⟨j₀, h₀⟩ := new {i₀} (by simp)
  have h₀ : i₀ ≠ j₀ := fun e => h₀ (by rw [e]; exact Finset.mem_singleton_self _)
  refine ⟨p, Λ i₀ j₀, see_p, lp, fun i j => ?_⟩
  by_cases h : i = j
  · subst h; rw [P.laws.self, P.same, smul_zero]
  · rw [form i j h, all i j i₀ j₀ h h₀]

#print axioms Pattern.table
#print axioms Pattern.square_see
#print axioms Pattern.square_comm
#print axioms Pattern.square_idle
#print axioms Pattern.choose
#print axioms Pattern.idle_idle
#print axioms Pattern.forced
end Table
