import Mostgood
import Gravitytime
import Allrules

/- **Most of every state of gravity follows Schrödinger's equation.**

The equations of general relativity at finitely many places (`Gravitytime`), and the theorem on all starts together (`Moststates`).

**What is proved.** The heavy variables are the six numbers of the metric of space at each place. Choose any lapse and any shift, as smooth functions of the metric. Take any closed and bounded set of starts (a metric and its momentum at every place) from which the histories go on for the time `T` and stay in a closed and bounded set of positive metrics. There is one number `D` such that for every `K ≥ 1` and every state that obeys all the equations of Hamilton and of the momentum:
1. The squares of the errors against Schrödinger's equation with the energy `∑ N E + ∑ S P`, added up over the starts of a grid, are at most `D / K` times the whole of the state near these metrics (`gravity_sum`).
2. The starts at which the relative error is larger than `r / √K` at some moment carry together at most the share `D / r²` of the state (`gravity_few`).

3. Near every history that relativity allows, the set of starts can be a whole ball (`gravity_near`).
4. On a lattice whose curvature is made from the differences between neighbours, such a ball exists around every universe that is the same at all places and stretches along its axes (`lattice_few`). The ball also contains metrics that differ from place to place.

In these four no history is chosen, and nothing is asked of the state besides the equations. But they are about the starts of a given set.

5. Nearly all of a state follows Schrödinger's equation (`gravity_follow`). Here the set of starts is not given either. Take any closed and bounded set `k₀` of positive metrics. Choose the allowed error, the allowed share, and a bound for the momenta of gravity in the state. There is a time `T > 0`, so that for all large `K` the following is true for every state with such momenta that obeys all the equations. Consider all starts of a grid with metrics in `k₀` and with any momenta. The starts that are not good have together at most this share of the state. A start is good (`Good`) if it breaks no rule of relativity by more than `δ`, a history of Arnowitt, Deser and Misner goes on from it for the time `T`, and the content follows Schrödinger's equation along it with the allowed error.
6. The same for any time `T`, as large as one likes (`gravity_always`). Then some histories leave the region in which they are followed, towards a singularity for example (`Leaves`). All starts that are neither good nor leave have together at most the chosen share.
7. Every state, without any condition (`gravity_every`). The bound for the momenta of the state is a hypothesis in `gravity_follow` and `gravity_always`. Without it one can choose how large the momenta of the starts may be that are looked at. Of these starts, those that are neither good nor leave have together at most the chosen share. What is left out is told by its momenta.
8. The share of the good starts (`gravity_share`, `gravity_share_always`). In the parts before, the share is one of the state on the larger set `B`. If the state on `B` is at most `Λ` times the state on a set `Q` inside `k₀`, the starts that fail have together at most the share `ε` of the weight of the good ones. This condition on the state is needed: see below.

**What this does not show.** Not every state contains time. A state can grow like the exponential of `K` times a distance and not swing. Its momenta are bounded, but all its starts in `k₀` can fail (`growing.py`). The theorems are true for it, because its weight in `k₀` is then tiny against the weight at the rim of `B`. It is not shown that there are states other than zero that obey all the equations, if the places act on each other. The curvature is any smooth function of the metrics. The share is one of the integral of `‖Ψ‖²` over the metrics near the set `k`. This integral depends on the variables that are used for the metric, and it is not a probability. Histories that end before the time `T`, for example at a singularity, are not in the set. The histories are those of space without the content. In `gravity_follow` and `gravity_always` the bound for the momenta is a hypothesis on the state. In `gravity_every` nothing is said about how much of the state has larger momenta. In `gravity_follow` the time `T` can be short. In `gravity_always` and `gravity_every` nothing is said about how much of the state leaves. `Mostexample` has states for which everything is met and the good starts carry weight. -/
namespace Mostgravity
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Placegravity Strongweak Movingwave Gravitytime Historywave Anylaw Anyhistory Anylapse Anyevolution Anypart Manystarts Manytones Mostof Moststates Mostgood

variable {X : Type*} [Fintype X] [DecidableEq X] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The energies of the equations of all places are self-adjoint, the lapse and the shift together are smooth, and the energy of their sum is `∑ N E + ∑ S P`. -/
theorem parts {w : World X W} {n : ℕ} (o : w.Good n) {N : X → (X × Pair → ℝ) → ℝ} {S : X × Fin 3 → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X)) (sS : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (S y) (U X)) :
    (∀ y, ∀ q ∈ U X, ∀ u v, ⟪(w.laws y).energy q u, v⟫_ℂ = ⟪u, (w.laws y).energy q v⟫_ℂ) ∧ (∀ y, ContDiffOn ℝ (n + 3 : ℕ) (fun q => 2 * both N S y q) (U X)) ∧
      ∀ q, ∑ y, (2 * both N S y q) • (w.laws y).energy q = ∑ x, N x q • w.E x q + ∑ y, S y q • w.P y q := by
  have self : ∀ y, ∀ q ∈ U X, ∀ u v, ⟪(w.laws y).energy q u, v⟫_ℂ = ⟪u, (w.laws y).energy q v⟫_ℂ := by
    rintro (x | y)
    · exact fun q hq => real_self (o.self x q hq) _
    · exact fun q hq => real_self (o.self' y q hq) _
  have sb : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (fun q => 2 * both N S y q) (U X) := by
    rintro (x | y)
    · exact contDiffOn_const.mul (sN x)
    · exact contDiffOn_const.mul (sS y)
  refine ⟨self, sb, fun q => ?_⟩
  have two : ∀ (a : ℝ) (A : W →L[ℂ] W), (2 * a) • ((1 / 2 : ℝ) • A) = a • A := fun a A => by rw [smul_smul]; congr 1; ring
  rw [Fintype.sum_sum_type]
  exact congrArg₂ _ (Finset.sum_congr rfl fun x _ => two _ _) (Finset.sum_congr rfl fun y _ => two _ _)

/-- A state that obeys the equations is continuous, and it obeys each of them on every closed and bounded set of positive metrics. -/
theorem both_ways [Nonempty X] [CompleteSpace W] {w : World X W} {n : ℕ} (o : w.Good n) {K : ℝ} {Ψ : (X × Pair → ℝ) → W} (so : w.Obeyed K Ψ) {k : Set (X × Pair → ℝ)} (kc : IsCompact k) (kU : k ⊆ U X) : ContinuousOn Ψ (U X) ∧ ∀ y, Obeys (w.laws y) K k Ψ := by
  obtain ⟨Ψ₁, Ψ₂, s⟩ := so.energy (Classical.arbitrary X)
  exact ⟨s.cont, laws_obeyed o so kc kU⟩

/-- **The errors of all starts together, for gravity.** `w` are the equations of all places, `N` is any lapse and `S` any shift, as smooth functions of the metric. `Z` is a closed and bounded set of starts: a metric of space and its momentum at every place. From each of them the history that the equations of Arnowitt, Deser and Misner give goes on for the time `T` and stays in the closed and bounded set `k` of positive metrics. There is a number `D` such that for every `K ≥ 1` and every state that obeys all the equations: the squares of the errors against Schrödinger's equation with the energy `∑ N E + ∑ S P`, added up over the starts of a grid in `Z`, are at most `D / K` times the whole of the state near `k`. -/
theorem gravity_sum [Nonempty X] [CompleteSpace W] {w : World X W} {n : ℕ} (many : 3 * Fintype.card (X × Pair) ≤ 2 * n) (o : w.Good n) {N : X → (X × Pair → ℝ) → ℝ} {S : X × Fin 3 → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X)) (sS : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (S y) (U X))
    {T : ℝ} (T0 : 0 ≤ T) {Z : Set ((X × Pair → ℝ) × (X × Pair → ℝ))} (hZ : IsCompact Z) {k : Set (X × Pair → ℝ)} (hk : IsCompact k) (histories : ∀ z ∈ Z, ∃ q p, Motion (w.law N S) T q p ∧ q 0 = z.1 ∧ p 0 = z.2 ∧ ∀ s ∈ Icc 0 T, q s ∈ k)
    {R : ℝ} (R0 : 0 < R) (room : Metric.cthickening R k ⊆ U X) {M₀ : X × Pair → X × Pair → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : X × Pair → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ q p M c A, (∀ z ∈ Z, Motion (w.law N S) T (q z) (p z) ∧ Goes (w.law N S) T (q z) (p z) (M z) (c z) (A z) ∧ ∀ s ∈ Icc 0 T, q z s ∈ k) ∧ Begins Z M₀ q p M c A ∧
      ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → ∀ Ψ : (X × Pair → ℝ) → W, w.Obeyed K Ψ →
        ∀ φ : (X × Pair → ℝ) × (X × Pair → ℝ) → ℝ → W, (∀ z ∈ Z, ContinuousOn (φ z) (Icc 0 T) ∧ (∀ s ∈ Ioo 0 T, HasDerivAt (φ z) (-(Complex.I • (∑ x, N x (q z s) • w.E x (q z s) + ∑ y, S y (q z s) • w.P y (q z s)) (φ z s))) s) ∧ φ z 0 = answer K R q p M c A Ψ z 0) →
          ∀ (a₀ k₀ : X × Pair → ℝ) (G : Finset ((X × Pair → ℤ) × (X × Pair → ℤ))), (∀ x ∈ G, start K R a₀ k₀ x ∈ Z) → ∀ t : (X × Pair → ℤ) × (X × Pair → ℤ) → ℝ, (∀ x ∈ G, t x ∈ Icc 0 T) →
            ∑ x ∈ G, ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) (t x) - φ (start K R a₀ k₀ x) (t x)‖ ^ 2 ≤ D / K * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
  obtain ⟨self, sb, e⟩ := parts o sN sS
  obtain ⟨q, p, M, c, A, good, be, D, D0, h⟩ := places_most (C := w.laws) (N := fun y q => 2 * both N S y q) U_open many (laws_smooth o) self sb T0 hZ hk histories R0 room even₀ wide
  refine ⟨q, p, M, c, A, good, be, D, D0, fun K K1 Ψ so φ hφ => ?_⟩
  obtain ⟨cΨ, ob⟩ := both_ways o so hk.cthickening room
  refine h K K1 Ψ cΨ ob φ fun z hz => ?_
  obtain ⟨f₁, f₂, f₃⟩ := hφ z hz
  exact ⟨f₁, fun s hs => by rw [e]; exact f₂ s hs, f₃⟩

/-- **Most of every state of gravity follows Schrödinger's equation.** As in `gravity_sum`. Take any finitely many starts of a grid in `Z` from which the content does *not* follow Schrödinger's equation with the energy `∑ N E + ∑ S P` and the relative error `r / √K` for the time `T`. What the state says at these starts, squared and added up, is at most `D / r²` times the whole of the state near `k`. -/
theorem gravity_few [Nonempty X] [CompleteSpace W] {w : World X W} {n : ℕ} (many : 3 * Fintype.card (X × Pair) ≤ 2 * n) (o : w.Good n) {N : X → (X × Pair → ℝ) → ℝ} {S : X × Fin 3 → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X)) (sS : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (S y) (U X))
    {T : ℝ} (T0 : 0 ≤ T) {Z : Set ((X × Pair → ℝ) × (X × Pair → ℝ))} (hZ : IsCompact Z) {k : Set (X × Pair → ℝ)} (hk : IsCompact k) (histories : ∀ z ∈ Z, ∃ q p, Motion (w.law N S) T q p ∧ q 0 = z.1 ∧ p 0 = z.2 ∧ ∀ s ∈ Icc 0 T, q s ∈ k)
    {R : ℝ} (R0 : 0 < R) (room : Metric.cthickening R k ⊆ U X) {M₀ : X × Pair → X × Pair → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : X × Pair → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ q p M c A, (∀ z ∈ Z, Motion (w.law N S) T (q z) (p z) ∧ Goes (w.law N S) T (q z) (p z) (M z) (c z) (A z) ∧ ∀ s ∈ Icc 0 T, q z s ∈ k) ∧ Begins Z M₀ q p M c A ∧
      ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → ∀ Ψ : (X × Pair → ℝ) → W, w.Obeyed K Ψ →
        ∀ r, 0 < r → ∀ (a₀ k₀ : X × Pair → ℝ) (G : Finset ((X × Pair → ℤ) × (X × Pair → ℤ))), (∀ x ∈ G, start K R a₀ k₀ x ∈ Z ∧ ¬Schrodinger (fun s => ∑ y, N y (q (start K R a₀ k₀ x) s) • w.E y (q (start K R a₀ k₀ x) s) + ∑ y, S y (q (start K R a₀ k₀ x) s) • w.P y (q (start K R a₀ k₀ x) s)) T (r / √K) (answer K R q p M c A Ψ (start K R a₀ k₀ x))) →
          ∑ x ∈ G, ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) 0‖ ^ 2 ≤ D / r ^ 2 * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
  obtain ⟨self, sb, e⟩ := parts o sN sS
  obtain ⟨q, p, M, c, A, good, be, D, D0, h⟩ := places_few (C := w.laws) (N := fun y q => 2 * both N S y q) U_open many (laws_smooth o) self sb T0 hZ hk histories R0 room even₀ wide
  refine ⟨q, p, M, c, A, good, be, D, D0, fun K K1 Ψ so r r0 a₀ k₀ G hG => ?_⟩
  obtain ⟨cΨ, ob⟩ := both_ways o so hk.cthickening room
  exact h K K1 Ψ cΨ ob r r0 a₀ k₀ G fun x hx => ⟨(hG x hx).1, by simp only [e]; exact (hG x hx).2⟩

/-- **Near every history of gravity there are enough starts.** Take one history of Arnowitt, Deser and Misner on which space keeps a positive metric for the time `T`. Then the set `Z` in `gravity_few` can be a whole ball of starts around its start. -/
theorem gravity_near [CompleteSpace W] {w : World X W} {n : ℕ} (o : w.Good n) {N : X → (X × Pair → ℝ) → ℝ} {S : X × Fin 3 → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X)) (sS : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (S y) (U X))
    {T : ℝ} (T0 : 0 ≤ T) {q₀ p₀ : ℝ → X × Pair → ℝ} (y : Motion (w.law N S) T q₀ p₀) (inside : ∀ s ∈ Icc 0 T, q₀ s ∈ U X) :
    ∃ δ, 0 < δ ∧ ∃ k, IsCompact k ∧ k ⊆ U X ∧ ∀ z ∈ Metric.closedBall (q₀ 0, p₀ 0) δ, ∃ q p, Motion (w.law N S) T q p ∧ q 0 = z.1 ∧ p 0 = z.2 ∧ ∀ s ∈ Icc 0 T, q s ∈ k := by
  obtain ⟨self, sb, -⟩ := parts o sN sS
  exact starts_near U_open (laws_smooth o) self sb T0 y inside

/-- **An example on a lattice whose places act on each other.** The curvature of space and the momentum rules are made from the differences between neighbours. Take any universe that is the same at all places and stretches along its three axes, as in `Allrules.stretch_moves`. There is a whole ball of starts around its start, with metrics that differ from place to place too, and a number `D` such that for every `K ≥ 1` and every state that obeys all equations of the lattice: the starts of this ball at which the content does not follow Schrödinger's equation with the relative error `r / √K` carry together at most the share `D / r²` of the state near these metrics. The lapse at each place is the root of the determinant of the metric there, so a body at rest gets older by the integral of this root. -/
theorem lattice_few [Nonempty X] [CompleteSpace W] {w : World X W} {n : ℕ} (many : 3 * Fintype.card (X × Pair) ≤ 2 * n) (o : w.Good n) (go : Fin 3 → X ≃ X) (ε : ℝ)
    {T : ℝ} (T0 : 0 ≤ T) {b k : ℝ → Fin 3 → ℝ} (db : ∀ s ∈ Icc 0 T, ∀ a, HasDerivAt (fun s => b s a) (k s a - (∑ c, k s c) / 2) s) (dk : ∀ s ∈ Icc 0 T, ∀ a, HasDerivAt (fun s => k s a) (-(2 * w.Λ * Real.exp (2 * ∑ c, b s c))) s)
    {M₀ : X × Pair → X × Pair → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : X × Pair → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    let v := Evenspace.lattice w go ε
    let L := v.law (fun x q => √(met q x).det) fun _ _ => 0
    let z₀ : (X × Pair → ℝ) × (X × Pair → ℝ) := (Evenspace.even (Allrules.drawn (Allrules.size (b 0))), Evenspace.even (Allrules.drawn (Allrules.pull (b 0) (k 0))))
    ∃ δ R Q, 0 < δ ∧ 0 < R ∧ IsCompact Q ∧ Q ⊆ U X ∧ ∃ q p M c A, (∀ z ∈ Metric.closedBall z₀ δ, Motion L T (q z) (p z) ∧ Goes L T (q z) (p z) (M z) (c z) (A z) ∧ tube T R (q z) ⊆ Q) ∧ Begins (Metric.closedBall z₀ δ) M₀ q p M c A ∧
      ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → ∀ Ψ : (X × Pair → ℝ) → W, v.Obeyed K Ψ →
        ∀ r, 0 < r → ∀ (a₀ k₀ : X × Pair → ℝ) (G : Finset ((X × Pair → ℤ) × (X × Pair → ℤ))), (∀ x ∈ G, start K R a₀ k₀ x ∈ Metric.closedBall z₀ δ ∧ ¬Schrodinger (fun s => ∑ y, √(met (q (start K R a₀ k₀ x) s) y).det • w.E y (q (start K R a₀ k₀ x) s)) T (r / √K) (answer K R q p M c A Ψ (start K R a₀ k₀ x))) →
          ∑ x ∈ G, ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) 0‖ ^ 2 ≤ D / r ^ 2 * ∫ q in Q, ‖Ψ q‖ ^ 2 := by
  intro v L z₀
  have good := Evenspace.lattice_good o go ε
  have sN : ∀ x : X, ContDiffOn ℝ (n + 3 : ℕ) (fun q : X × Pair → ℝ => √(met q x).det) (U X) := fun x => root_smooth x
  have sS : ∀ y : X × Fin 3, ContDiffOn ℝ (n + 3 : ℕ) (fun _ : X × Pair → ℝ => (0 : ℝ)) (U X) := fun _ => contDiffOn_const
  obtain ⟨δ, δ0, Q, cQ, QU, hist⟩ := gravity_near good sN sS T0 (Allrules.stretch_moves w go ε db dk) fun s _ => Evenspace.even_in (Allrules.drawn_pos (Allrules.size_pos _))
  obtain ⟨R, R0, hR⟩ := cQ.exists_cthickening_subset_open U_open QU
  obtain ⟨q, p, M, c, A, all, be, D, D0, h⟩ := gravity_few many good sN sS T0 (isCompact_closedBall _ δ) cQ hist R0 hR even₀ wide
  refine ⟨δ, R, _, δ0, R0, cQ.cthickening, hR, q, p, M, c, A, fun z hz => ⟨(all z hz).1, (all z hz).2.1, tube_near R0 (all z hz).2.2⟩, be, D, D0, fun K K1 Ψ so r r0 a₀ k₀ G hG => h K K1 Ψ so r r0 a₀ k₀ G fun x hx => ⟨(hG x hx).1, ?_⟩⟩
  have := (hG x hx).2
  simpa only [zero_smul, Finset.sum_const_zero, add_zero] using this

/-- **A good start `z`**: a metric of space and its momentum at every place, from which the state `Ψ` tells time. The metric is in `k₀`. The rules of Hamilton and of the momentum are broken at no place by more than `δ`. A history of Arnowitt, Deser and Misner goes on from `z` for the time `T`, for the lapse `N` and the shift `S`, and stays with its surroundings in `B`. A packet of the shape `M₀` goes along it. And what the state says through this packet about the content follows Schrödinger's equation with the energy `∑ N E + ∑ S P` and the relative error `η`. -/
structure Good (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) (k₀ B : Set (X × Pair → ℝ)) (M₀ : X × Pair → X × Pair → ℂ) (δ T R η : ℝ)
    (q p : (X × Pair → ℝ) × (X × Pair → ℝ) → ℝ → X × Pair → ℝ) (M : (X × Pair → ℝ) × (X × Pair → ℝ) → ℝ → X × Pair → X × Pair → ℂ) (c : (X × Pair → ℝ) × (X × Pair → ℝ) → ℝ → ℂ) (A : (X × Pair → ℝ) × (X × Pair → ℝ) → ℝ → ℝ) (K : ℝ) (Ψ : (X × Pair → ℝ) → W) (z : (X × Pair → ℝ) × (X × Pair → ℝ)) : Prop where
  place : z.1 ∈ k₀
  energy : ∀ x, |w.rule z.2 z.1 x| ≤ δ
  momentum : ∀ y, |w.rule' z.2 z.1 y| ≤ δ
  history : Motion (w.law N S) T (q z) (p z)
  start : q z 0 = z.1 ∧ p z 0 = z.2
  inside : tube T R (q z) ⊆ B
  packet : Goes (w.law N S) T (q z) (p z) (M z) (c z) (A z)
  shape : M z 0 = M₀ ∧ c z 0 = 1 ∧ A z 0 = 0
  time : Schrodinger (fun s => ∑ x, N x (q z s) • w.E x (q z s) + ∑ y, S y (q z s) • w.P y (q z s)) T η (answer K R q p M c A Ψ z)

/-- **Nearly all of a state of gravity follows Schrödinger's equation, and no history is given.** `w` are the equations of general relativity at every place, `N` is any lapse and `S` any shift. Take any closed and bounded set `k₀` of positive metrics. There are a radius `R`, a closed and bounded set `B` of positive metrics, which contains all points within `R` of `k₀`, and a number `c₀ > 0` with this property. Choose how large the momenta of gravity may be (`P`), which error is allowed (`η`), which share may fail (`ε`), and by how much a start may break the rules of relativity (`δ`). Then there is a time `T > 0` such that for all `K` from some number on, and for every state that obeys all equations of Hamilton and of the momentum and whose momenta near `k₀` are at most `P` in the mean, the following is true for the starts of any grid with metrics in `k₀`.

First, all starts that are not good have together at most the weight `ε` times the state on `B`. Second, for every closed and bounded set `Q` a little inside `k₀`, the good starts have together at least the weight `c₀` times the state on `Q`, less `ε` times the state on `B`. -/
theorem gravity_follow [Nonempty X] [CompleteSpace W] {w : World X W} {n : ℕ} (many : 3 * Fintype.card (X × Pair) ≤ 2 * n) (o : w.Good n) {N : X → (X × Pair → ℝ) → ℝ} {S : X × Fin 3 → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X)) (sS : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (S y) (U X))
    {k₀ : Set (X × Pair → ℝ)} (hk₀ : IsCompact k₀) (within : k₀ ⊆ U X) {M₀ : X × Pair → X × Pair → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : X × Pair → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R B c₀, 0 < R ∧ IsCompact B ∧ B ⊆ U X ∧ Metric.cthickening R k₀ ⊆ B ∧ 0 < c₀ ∧ ∀ P δ ε : ℝ, 0 < δ → 0 < ε → ∃ T, 0 < T ∧
      ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (X × Pair → ℝ) → W) (Ψ₁ : X × Pair → (X × Pair → ℝ) → W), w.Obeyed K Ψ → (∀ i, ContinuousOn (Ψ₁ i) (U X)) → (∀ i, SlopeOn (U X) (along i) Ψ (Ψ₁ i)) →
        ∑ i, ∫ q in Metric.cthickening R k₀, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ P ^ 2 * ∫ q in Metric.cthickening R k₀, ‖Ψ q‖ ^ 2 → ∀ a₀ b₀ : X × Pair → ℝ,
          (∀ F : Finset ((X × Pair → ℤ) × (X × Pair → ℤ)), (∀ x ∈ F, spot K a₀ x.1 ∈ k₀ ∧ ¬Good w N S k₀ B M₀ δ T R η q p M c A K Ψ (start K R a₀ b₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∫ q in B, ‖Ψ q‖ ^ 2) ∧
          ∀ Q : Set (X × Pair → ℝ), IsCompact Q → (∀ q ∈ Q, ∀ a, far (q - a) ≤ Fintype.card (X × Pair) / K → a ∈ k₀) →
            ∃ G : Finset ((X × Pair → ℤ) × (X × Pair → ℤ)), (∀ x ∈ G, Good w N S k₀ B M₀ δ T R η q p M c A K Ψ (start K R a₀ b₀ x)) ∧ c₀ * ∫ q in Q, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) + ε * ∫ q in B, ‖Ψ q‖ ^ 2 := by
  obtain ⟨self, sb, e⟩ := parts o sN sS
  obtain ⟨R, B, c₀, R0, cB, BU, room, c0, h⟩ := most_follow (C := w.laws) (N := fun y q => 2 * both N S y q) U_open many (laws_smooth o) self sb hk₀ within even₀ wide
  refine ⟨R, B, c₀, R0, cB, BU, room, c0, fun P δ ε δ0 ε0 => ?_⟩
  obtain ⟨ρ, T, T0, q, p, M, c, A, good, be, h⟩ := h P δ ε δ0 ε0
  refine ⟨T, T0, q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h η η0
  refine ⟨K₀, K1, fun K hK Ψ Ψ₁ so cΨ₁ slope hP a₀ b₀ => ?_⟩
  obtain ⟨cΨ, ob⟩ := both_ways o so cB BU
  obtain ⟨h₁, h₂⟩ := h K hK Ψ Ψ₁ cΨ cΨ₁ slope ob hP a₀ b₀
  simp only [e] at h₁ h₂
  have is : ∀ z ∈ Near w.laws k₀ ρ δ, Schrodinger (fun s => ∑ x, N x (q z s) • w.E x (q z s) + ∑ y, S y (q z s) • w.P y (q z s)) T η (answer K R q p M c A Ψ z) → Good w N S k₀ B M₀ δ T R η q p M c A K Ψ z := fun z near follows => by
    obtain ⟨m, g, t⟩ := good z near
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := be z near
    exact ⟨near.1, fun x => by rw [← ham_inl]; exact near.2.2 (.inl x), fun y => by rw [← ham_inr]; exact near.2.2 (.inr y), m, ⟨e₁, e₂⟩, t, g, ⟨e₃, e₄, e₅⟩, follows⟩
  refine ⟨fun F hF => h₁ F fun x hx => ⟨(hF x hx).1, fun b => (hF x hx).2 (is _ b.1 b.2)⟩, fun Q cQ inside => ?_⟩
  obtain ⟨G, hG, sum⟩ := h₂ Q cQ inside
  exact ⟨G, fun x hx => is _ (hG x hx).1 (hG x hx).2, sum⟩

/-- **A start `z` that leaves**: the history of Arnowitt, Deser and Misner from `z`, for the lapse `N` and the shift `S`, does not last for the time `T` in `k` with momenta of at most `b`. It may run out of `k`, towards a singularity for example, or its momentum may grow beyond `b`. -/
def Leaves (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) (k : Set (X × Pair → ℝ)) (T b : ℝ) (z : (X × Pair → ℝ) × (X × Pair → ℝ)) : Prop :=
  ¬∃ q p, Motion (w.law N S) T q p ∧ q 0 = z.1 ∧ p 0 = z.2 ∧ ∀ s ∈ Icc 0 T, q s ∈ k ∧ ‖p s‖ ≤ b

/-- **For any length of time, nearly all of a state of gravity either tells time or leaves.** As `gravity_follow`, but the time `T` can be chosen, as large as one likes. `k` is a closed and bounded set of positive metrics that contains `k₀`. In it the histories are followed. `b` is a bound for their momenta, and it can be chosen as large as one likes too. For all `K` from some number on, and for every state that obeys all the equations and whose momenta near `k₀` are at most `P` in the mean: all starts with metrics in `k₀` that are neither good nor leave have together at most the weight `ε` times the state on `B`. And the good starts, with those that leave, have together at least the weight `c₀` times the state on `Q`, less `ε` times the state on `B`. -/
theorem gravity_always [Nonempty X] [CompleteSpace W] {w : World X W} {n : ℕ} (many : 3 * Fintype.card (X × Pair) ≤ 2 * n) (o : w.Good n) {N : X → (X × Pair → ℝ) → ℝ} {S : X × Fin 3 → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X)) (sS : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (S y) (U X))
    {k₀ k : Set (X × Pair → ℝ)} (hk₀ : IsCompact k₀) (hk : IsCompact k) (sub : k₀ ⊆ k) (within : k ⊆ U X) {M₀ : X × Pair → X × Pair → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : X × Pair → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R B c₀, 0 < R ∧ IsCompact B ∧ B ⊆ U X ∧ Metric.cthickening R k₀ ⊆ B ∧ 0 < c₀ ∧ ∀ P δ ε : ℝ, 0 < δ → 0 < ε → ∀ T b, 0 ≤ T →
      ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (X × Pair → ℝ) → W) (Ψ₁ : X × Pair → (X × Pair → ℝ) → W), w.Obeyed K Ψ → (∀ i, ContinuousOn (Ψ₁ i) (U X)) → (∀ i, SlopeOn (U X) (along i) Ψ (Ψ₁ i)) →
        ∑ i, ∫ q in Metric.cthickening R k₀, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ P ^ 2 * ∫ q in Metric.cthickening R k₀, ‖Ψ q‖ ^ 2 → ∀ a₀ b₀ : X × Pair → ℝ,
          (∀ F : Finset ((X × Pair → ℤ) × (X × Pair → ℤ)), (∀ x ∈ F, spot K a₀ x.1 ∈ k₀ ∧ ¬Good w N S k₀ B M₀ δ T R η q p M c A K Ψ (start K R a₀ b₀ x) ∧ ¬Leaves w N S k T b (start K R a₀ b₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∫ q in B, ‖Ψ q‖ ^ 2) ∧
          ∀ Q : Set (X × Pair → ℝ), IsCompact Q → (∀ q ∈ Q, ∀ a, far (q - a) ≤ Fintype.card (X × Pair) / K → a ∈ k₀) →
            ∃ G V : Finset ((X × Pair → ℤ) × (X × Pair → ℤ)), (∀ x ∈ G, Good w N S k₀ B M₀ δ T R η q p M c A K Ψ (start K R a₀ b₀ x)) ∧ (∀ x ∈ V, spot K a₀ x.1 ∈ k₀ ∧ Leaves w N S k T b (start K R a₀ b₀ x)) ∧
              c₀ * ∫ q in Q, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) + ∑ x ∈ V, heft K R M₀ Ψ (start K R a₀ b₀ x) + ε * ∫ q in B, ‖Ψ q‖ ^ 2 := by
  obtain ⟨self, sb, e⟩ := parts o sN sS
  obtain ⟨R, B, c₀, R0, cB, BU, room, c0, h⟩ := most_always (C := w.laws) (N := fun y q => 2 * both N S y q) U_open many (laws_smooth o) self sb hk₀ hk sub within even₀ wide
  refine ⟨R, B, c₀, R0, cB, BU, room, c0, fun P δ ε δ0 ε0 T b T0 => ?_⟩
  obtain ⟨ρ, h⟩ := h P δ ε δ0 ε0
  obtain ⟨q, p, M, c, A, good, be, h⟩ := h T b T0
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h η η0
  refine ⟨K₀, K1, fun K hK Ψ Ψ₁ so cΨ₁ slope hP a₀ b₀ => ?_⟩
  obtain ⟨cΨ, ob⟩ := both_ways o so cB BU
  obtain ⟨h₁, h₂⟩ := h K hK Ψ Ψ₁ cΨ cΨ₁ slope ob hP a₀ b₀
  simp only [e] at h₁ h₂
  have is : ∀ z ∈ Near w.laws k₀ ρ δ ∩ Lasts (w.law N S) T k b, Schrodinger (fun s => ∑ x, N x (q z s) • w.E x (q z s) + ∑ y, S y (q z s) • w.P y (q z s)) T η (answer K R q p M c A Ψ z) → Good w N S k₀ B M₀ δ T R η q p M c A K Ψ z := fun z near follows => by
    obtain ⟨m, g, t⟩ := good z near
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := be z near
    exact ⟨near.1.1, fun x => by rw [← ham_inl]; exact near.1.2.2 (.inl x), fun y => by rw [← ham_inr]; exact near.1.2.2 (.inr y), m, ⟨e₁, e₂⟩, t, g, ⟨e₃, e₄, e₅⟩, follows⟩
  refine ⟨fun F hF => h₁ F fun x hx => ⟨(hF x hx).1, fun _ => not_not.mp (hF x hx).2.2, fun b => (hF x hx).2.1 (is _ b.1 b.2)⟩, fun Q cQ inside => ?_⟩
  obtain ⟨G, V, hG, hV, sum⟩ := h₂ Q cQ inside
  exact ⟨G, V, fun x hx => is _ (hG x hx).1 (hG x hx).2, fun x hx => ⟨(hV x hx).1.1, (hV x hx).2⟩, sum⟩

/-- **Every state of gravity, without any condition.** As `gravity_always`, but nothing at all is asked of the state besides the equations. `ρ` is a bound for the momenta of the starts that are looked at. It can be chosen as large as one likes, and so can the time `T`. For all `K` from some number on, and for every state that obeys all equations of Hamilton and of the momentum: of the starts of any grid with metrics in `k₀` and momenta of at most `ρ`, those that are neither good nor leave have together at most the weight `ε` times the state on `B`. -/
theorem gravity_every [Nonempty X] [CompleteSpace W] {w : World X W} {n : ℕ} (many : 3 * Fintype.card (X × Pair) ≤ 2 * n) (o : w.Good n) {N : X → (X × Pair → ℝ) → ℝ} {S : X × Fin 3 → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X)) (sS : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (S y) (U X))
    {k₀ k : Set (X × Pair → ℝ)} (hk₀ : IsCompact k₀) (hk : IsCompact k) (sub : k₀ ⊆ k) (within : k ⊆ U X) {M₀ : X × Pair → X × Pair → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : X × Pair → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R B, 0 < R ∧ IsCompact B ∧ B ⊆ U X ∧ ∀ ρ δ ε T b : ℝ, 0 ≤ ρ → 0 < δ → 0 < ε → 0 ≤ T →
      ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ : (X × Pair → ℝ) → W, w.Obeyed K Ψ → ∀ (a₀ b₀ : X × Pair → ℝ) (F : Finset ((X × Pair → ℤ) × (X × Pair → ℤ))),
        (∀ x ∈ F, spot K a₀ x.1 ∈ k₀ ∧ ∑ i, push K R b₀ x.2 i ^ 2 ≤ ρ ^ 2 ∧ ¬Good w N S k₀ B M₀ δ T R η q p M c A K Ψ (start K R a₀ b₀ x) ∧ ¬Leaves w N S k T b (start K R a₀ b₀ x)) →
          ∑ x ∈ F, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∫ q in B, ‖Ψ q‖ ^ 2 := by
  obtain ⟨self, sb, e⟩ := parts o sN sS
  obtain ⟨R, B, R0, cB, BU, h⟩ := most_every (C := w.laws) (N := fun y q => 2 * both N S y q) U_open many (laws_smooth o) self sb hk₀ hk sub within even₀ wide
  refine ⟨R, B, R0, cB, BU, fun ρ δ ε T b ρ0 δ0 ε0 T0 => ?_⟩
  obtain ⟨q, p, M, c, A, good, be, h⟩ := h ρ δ ε T b ρ0 δ0 ε0 T0
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h η η0
  refine ⟨K₀, K1, fun K hK Ψ so a₀ b₀ F hF => ?_⟩
  obtain ⟨cΨ, ob⟩ := both_ways o so cB BU
  have h₁ := h K hK Ψ cΨ ob a₀ b₀ F
  simp only [e] at h₁
  refine h₁ fun x hx => ⟨(hF x hx).1, (hF x hx).2.1, fun _ => not_not.mp (hF x hx).2.2.2, fun ⟨near, follows⟩ => (hF x hx).2.2.1 ?_⟩
  obtain ⟨m, g, t⟩ := good _ near
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := be _ near
  exact ⟨near.1.1, fun x => by rw [← ham_inl]; exact near.1.2.2 (.inl x), fun y => by rw [← ham_inr]; exact near.1.2.2 (.inr y), m, ⟨e₁, e₂⟩, t, g, ⟨e₃, e₄, e₅⟩, follows⟩

/-- From a share of the state on `B` to a share of the starts that are good. `b` is the state on `B`, `q` the state on `Q`, `g` the weight of the good starts and `f` the weight of those that fail. -/
theorem shares {c₀ ε Λ b q g f : ℝ} (c0 : 0 < c₀) (ε0 : 0 < ε) (Λ0 : 0 ≤ Λ) (q0 : 0 ≤ q) (near : b ≤ Λ * q) (few : f ≤ ε * c₀ / ((1 + ε) * (Λ + 1)) * b) (many : c₀ * q ≤ g + ε * c₀ / ((1 + ε) * (Λ + 1)) * b) : c₀ / (1 + ε) * q ≤ g ∧ f ≤ ε * g := by
  have s : ε * c₀ / ((1 + ε) * (Λ + 1)) * b ≤ ε * (c₀ / (1 + ε) * q) := by
    refine (mul_le_mul_of_nonneg_left (near.trans (by nlinarith : Λ * q ≤ (Λ + 1) * q)) (by positivity)).trans_eq ?_
    field_simp
  have e : c₀ * q = c₀ / (1 + ε) * q + ε * (c₀ / (1 + ε) * q) := by field_simp
  have a : c₀ / (1 + ε) * q ≤ g := by linarith
  exact ⟨a, (few.trans s).trans (mul_le_mul_of_nonneg_left a ε0.le)⟩

/-- **Nearly all of what a state says comes from good starts**, if the state is not much smaller in the region than around it. As `gravity_follow`, with one more condition on the state: the whole of it on `B` is at most `Λ` times the whole of it on a set `Q` a little inside `k₀`. `Λ` can be any number that does not depend on `K`. Then there are finitely many good starts with a weight of at least `c₀ / (1 + ε)` times the state on `Q`, and all starts with metrics in `k₀` that are not good have together at most the share `ε` of the weight of these good starts. The condition cannot be left out. A state that grows like the exponential of `K` times a distance obeys the equations of `gravity_follow`, but its starts in `k₀` can all fail. -/
theorem gravity_share [Nonempty X] [CompleteSpace W] {w : World X W} {n : ℕ} (many : 3 * Fintype.card (X × Pair) ≤ 2 * n) (o : w.Good n) {N : X → (X × Pair → ℝ) → ℝ} {S : X × Fin 3 → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X)) (sS : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (S y) (U X))
    {k₀ : Set (X × Pair → ℝ)} (hk₀ : IsCompact k₀) (within : k₀ ⊆ U X) {M₀ : X × Pair → X × Pair → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : X × Pair → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R B c₀, 0 < R ∧ IsCompact B ∧ B ⊆ U X ∧ Metric.cthickening R k₀ ⊆ B ∧ 0 < c₀ ∧ ∀ P Λ δ ε : ℝ, 0 ≤ Λ → 0 < δ → 0 < ε → ∃ T, 0 < T ∧
      ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (X × Pair → ℝ) → W) (Ψ₁ : X × Pair → (X × Pair → ℝ) → W), w.Obeyed K Ψ → (∀ i, ContinuousOn (Ψ₁ i) (U X)) → (∀ i, SlopeOn (U X) (along i) Ψ (Ψ₁ i)) →
        ∑ i, ∫ q in Metric.cthickening R k₀, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ P ^ 2 * ∫ q in Metric.cthickening R k₀, ‖Ψ q‖ ^ 2 →
          ∀ Q : Set (X × Pair → ℝ), IsCompact Q → (∀ q ∈ Q, ∀ a, far (q - a) ≤ Fintype.card (X × Pair) / K → a ∈ k₀) → ∫ q in B, ‖Ψ q‖ ^ 2 ≤ Λ * ∫ q in Q, ‖Ψ q‖ ^ 2 → ∀ a₀ b₀ : X × Pair → ℝ,
            ∃ G : Finset ((X × Pair → ℤ) × (X × Pair → ℤ)), (∀ x ∈ G, Good w N S k₀ B M₀ δ T R η q p M c A K Ψ (start K R a₀ b₀ x)) ∧ c₀ / (1 + ε) * ∫ q in Q, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) ∧
              ∀ F : Finset ((X × Pair → ℤ) × (X × Pair → ℤ)), (∀ x ∈ F, spot K a₀ x.1 ∈ k₀ ∧ ¬Good w N S k₀ B M₀ δ T R η q p M c A K Ψ (start K R a₀ b₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) := by
  obtain ⟨R, B, c₀, R0, cB, BU, room, c0, h⟩ := gravity_follow many o sN sS hk₀ within even₀ wide
  refine ⟨R, B, c₀, R0, cB, BU, room, c0, fun P Λ δ ε Λ0 δ0 ε0 => ?_⟩
  obtain ⟨T, T0, q, p, M, c, A, h⟩ := h P δ (ε * c₀ / ((1 + ε) * (Λ + 1))) δ0 (by positivity)
  refine ⟨T, T0, q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h η η0
  refine ⟨K₀, K1, fun K hK Ψ Ψ₁ so cΨ₁ slope hP Q cQ inside near a₀ b₀ => ?_⟩
  obtain ⟨h₁, h₂⟩ := h K hK Ψ Ψ₁ so cΨ₁ slope hP a₀ b₀
  obtain ⟨G, hG, sum⟩ := h₂ Q cQ inside
  have q0 : 0 ≤ ∫ q in Q, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  exact ⟨G, hG, (shares (f := 0) c0 ε0 Λ0 q0 near (by simpa using h₁ ∅ (by simp)) sum).1, fun F hF => (shares c0 ε0 Λ0 q0 near (h₁ F hF) sum).2⟩

/-- The same for any time `T`, as `gravity_always`. The starts in `V` leave. All starts that are neither good nor leave have together at most the share `ε` of the weight of the good ones and of those that leave. -/
theorem gravity_share_always [Nonempty X] [CompleteSpace W] {w : World X W} {n : ℕ} (many : 3 * Fintype.card (X × Pair) ≤ 2 * n) (o : w.Good n) {N : X → (X × Pair → ℝ) → ℝ} {S : X × Fin 3 → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X)) (sS : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (S y) (U X))
    {k₀ k : Set (X × Pair → ℝ)} (hk₀ : IsCompact k₀) (hk : IsCompact k) (sub : k₀ ⊆ k) (within : k ⊆ U X) {M₀ : X × Pair → X × Pair → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : X × Pair → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R B c₀, 0 < R ∧ IsCompact B ∧ B ⊆ U X ∧ Metric.cthickening R k₀ ⊆ B ∧ 0 < c₀ ∧ ∀ P Λ δ ε : ℝ, 0 ≤ Λ → 0 < δ → 0 < ε → ∀ T b, 0 ≤ T →
      ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ (Ψ : (X × Pair → ℝ) → W) (Ψ₁ : X × Pair → (X × Pair → ℝ) → W), w.Obeyed K Ψ → (∀ i, ContinuousOn (Ψ₁ i) (U X)) → (∀ i, SlopeOn (U X) (along i) Ψ (Ψ₁ i)) →
        ∑ i, ∫ q in Metric.cthickening R k₀, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ P ^ 2 * ∫ q in Metric.cthickening R k₀, ‖Ψ q‖ ^ 2 →
          ∀ Q : Set (X × Pair → ℝ), IsCompact Q → (∀ q ∈ Q, ∀ a, far (q - a) ≤ Fintype.card (X × Pair) / K → a ∈ k₀) → ∫ q in B, ‖Ψ q‖ ^ 2 ≤ Λ * ∫ q in Q, ‖Ψ q‖ ^ 2 → ∀ a₀ b₀ : X × Pair → ℝ,
            ∃ G V : Finset ((X × Pair → ℤ) × (X × Pair → ℤ)), (∀ x ∈ G, Good w N S k₀ B M₀ δ T R η q p M c A K Ψ (start K R a₀ b₀ x)) ∧ (∀ x ∈ V, spot K a₀ x.1 ∈ k₀ ∧ Leaves w N S k T b (start K R a₀ b₀ x)) ∧
              c₀ / (1 + ε) * ∫ q in Q, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) + ∑ x ∈ V, heft K R M₀ Ψ (start K R a₀ b₀ x) ∧
              ∀ F : Finset ((X × Pair → ℤ) × (X × Pair → ℤ)), (∀ x ∈ F, spot K a₀ x.1 ∈ k₀ ∧ ¬Good w N S k₀ B M₀ δ T R η q p M c A K Ψ (start K R a₀ b₀ x) ∧ ¬Leaves w N S k T b (start K R a₀ b₀ x)) →
                ∑ x ∈ F, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * (∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) + ∑ x ∈ V, heft K R M₀ Ψ (start K R a₀ b₀ x)) := by
  obtain ⟨R, B, c₀, R0, cB, BU, room, c0, h⟩ := gravity_always many o sN sS hk₀ hk sub within even₀ wide
  refine ⟨R, B, c₀, R0, cB, BU, room, c0, fun P Λ δ ε Λ0 δ0 ε0 T b T0 => ?_⟩
  obtain ⟨q, p, M, c, A, h⟩ := h P δ (ε * c₀ / ((1 + ε) * (Λ + 1))) δ0 (by positivity) T b T0
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h η η0
  refine ⟨K₀, K1, fun K hK Ψ Ψ₁ so cΨ₁ slope hP Q cQ inside near a₀ b₀ => ?_⟩
  obtain ⟨h₁, h₂⟩ := h K hK Ψ Ψ₁ so cΨ₁ slope hP a₀ b₀
  obtain ⟨G, V, hG, hV, sum⟩ := h₂ Q cQ inside
  have q0 : 0 ≤ ∫ q in Q, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  exact ⟨G, V, hG, hV, (shares (f := 0) c0 ε0 Λ0 q0 near (by simpa using h₁ ∅ (by simp)) sum).1, fun F hF => (shares c0 ε0 Λ0 q0 near (h₁ F hF) sum).2⟩

#print axioms parts
#print axioms both_ways
#print axioms gravity_sum
#print axioms gravity_few
#print axioms gravity_near
#print axioms lattice_few
#print axioms gravity_follow
#print axioms gravity_always
#print axioms gravity_every
#print axioms shares
#print axioms gravity_share
#print axioms gravity_share_always
end Mostgravity
