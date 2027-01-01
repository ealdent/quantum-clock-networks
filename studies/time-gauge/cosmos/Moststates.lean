import Mostof
import Allneighbours
import Wholestory

/- **Most of what a state without time says follows Schrödinger's equation.**

This puts the parts together: `Allneighbours` (how the answers change), `Fromstart` (the error from the start), `Manytones` (the sum over all starts), `Familypackets` (packets for all histories of a family) and `Mostof` (the sum of the errors).

**What is proved.**
1. There is one equation without time for each of finitely many places, with any coefficients that are smooth on an open set `U`, and any lapse at each place. Take any closed and bounded set `Z` of starts from which the histories that Hamilton's equations give go on for the time `T` and stay in a closed and bounded part `k` of `U`. There is one number `D` such that for every `K ≥ 1` and for every state that obeys all the equations: the squares of the errors against Schrödinger's equation, added up over the starts of any grid in `Z`, are at most `D / K` times the whole of the state near `k` (`places_most`). Nothing else is asked of the state. It does not have to be a wave of a certain form, and it does not have to be large on a chosen history.
2. So the starts at which the content does not follow Schrödinger's equation with the relative error `r / √K` carry together at most the share `D / r²` of the state (`places_few`).
3. Near every history that stays in `U` the set `Z` can be a whole ball of starts (`starts_near`).

That the starts at which the rule of an equation is broken carry little is in `Wholeweight`, and both together in `Mostgood`.

**What this does not show.** The limits of `Mostof` and of `Wholestory` are also limits here. It is not shown that there are states other than zero that obey the equations of many places that act on each other. `D` depends on `Z`, `k`, `T`, `R`, the lapse and the number of variables, and it is not computed. -/
namespace Moststates
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Movingwave Historywave Anylaw Anyhistory Anyevolution Anypart Manystarts Manytones Fromstart Mostof Strongweak Anylapse Anygoes Wholestory Familypackets

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

section
variable {L : Law ι W} {n : ℕ} {T R : ℝ} {Z : Set ((ι → ℝ) × (ι → ℝ))} {q p : (ι → ℝ) × (ι → ℝ) → ℝ → ι → ℝ} {M : (ι → ℝ) × (ι → ℝ) → ℝ → ι → ι → ℂ} {c : (ι → ℝ) × (ι → ℝ) → ℝ → ℂ} {A : (ι → ℝ) × (ι → ℝ) → ℝ → ℝ} {M₀ : ι → ι → ℂ}

/-- **The errors of all starts together**, for an equation with smooth coefficients. -/
theorem errors [CompleteSpace W] (o : L.Smooth n) (self : ∀ q x y, ⟪L.energy q x, y⟫_ℂ = ⟪x, L.energy q y⟫_ℂ) (many : 3 * Fintype.card ι ≤ 2 * n) (T0 : 0 ≤ T) (R0 : 0 < R) (F : Flows L T Z q p M c A)
    (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (be : Begins Z M₀ q p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ B, MeasurableSet B → IntegrableOn (fun q => ‖Ψ q‖ ^ 2) B → (∀ z ∈ Z, tube T R (q z) ⊆ B ∧ Obeys L K (tube T R (q z)) Ψ) →
      ∀ φ, Contents L T Z q (answer K R q p M c A Ψ) φ → ∀ (a₀ k₀ : ι → ℝ) (G : Finset ((ι → ℤ) × (ι → ℤ))), (∀ x ∈ G, start K R a₀ k₀ x ∈ Z) → ∀ t : (ι → ℤ) × (ι → ℤ) → ℝ, (∀ x ∈ G, t x ∈ Icc 0 T) →
        ∑ x ∈ G, ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) (t x) - φ (start K R a₀ k₀ x) (t x)‖ ^ 2 ≤ C / K * ∫ q in B, ‖Ψ q‖ ^ 2 := by
  obtain ⟨e, he⟩ := (F.compact.prod isCompact_Icc).exists_bound_of_continuousOn (o.energy.continuous.comp_continuousOn F.place)
  have moves : Changes L n T R Z q p M c A := fun m => by
    obtain ⟨C, C0, h⟩ := Allneighbours.neighbours_move F o R0 m
    exact ⟨C, C0, fun K K1 Ψ cΨ z hz so l hl => ⟨Allneighbours.neighbours_cont F o R0 K cΨ hz l, h K K1 Ψ cΨ z hz so l hl⟩⟩
  exact sum_errors many T0 R0 moves (Allneighbours.neighbours_le F R0) F wide be (e := |e|) (abs_nonneg e) (fun z hz s hs => (he (z, s) ⟨hz, hs⟩).trans (le_abs_self e)) fun z _ s _ => self _

end

/-! ### One equation for each place, on an open set -/
section
variable {X : Type*} [Fintype X]

/-- Smooth laws and smooth lapses everywhere that do the same as the given ones on a closed and bounded part `k` of an open set `U`. -/
theorem stand_ins_in {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U)
    {k : Set (ι → ℝ)} (hk : IsCompact k) (inside : k ⊆ U) :
    ∃ (C' : X → Law ι W) (N' : X → (ι → ℝ) → ℝ), (∀ x, (C' x).Smooth n) ∧ (∀ x q u v, ⟪(C' x).energy q u, v⟫_ℂ = ⟪u, (C' x).energy q v⟫_ℂ) ∧ (∀ x, ContDiff ℝ (n + 3 : ℕ) (N' x))
      ∧ (∀ q ∈ k, Alike (total fun x => times (C x) (N x)) (total fun x => times (C' x) (N' x)) q)
      ∧ (∀ q ∈ k, ∀ x, (C' x).energy q = (C x).energy q ∧ N' x q = N x q ∧ ∀ p, ham (C' x) p q = ham (C x) p q)
      ∧ ∀ Ψ : (ι → ℝ) → W, ContinuousOn Ψ U → ∃ Ψ' : (ι → ℝ) → W, Continuous Ψ' ∧ (∀ q ∈ k, Ψ' q = Ψ q) ∧ ∀ S ⊆ k, ∀ K x, Obeys (C x) K S Ψ → Obeys (C' x) K S Ψ' := by
  obtain ⟨k₁, kc, tk, kU⟩ := exists_compact_between hk Uo inside
  have sub : k ⊆ k₁ := fun q hq => interior_subset (tk hq)
  choose C' o' same self' _ using fun x => whole Uo kc kU (o x)
  choose N' sN' sameN using fun x => extend Uo kc kU (sN x)
  obtain ⟨χ, k', sχ, χ1, kc', kU', z⟩ := cut Uo kc kU 1
  refine ⟨C', N', o', fun x => self' x (self x), sN', fun q hq => ?_, fun q hq x => ?_, fun Ψ cΨ => ⟨fun q => χ q • Ψ q, glue Uo kc' kU' (sχ.continuous.continuousOn.smul cΨ) fun q hq => by rw [z q hq, zero_smul], fun q hq => by simp only [χ1 q (sub hq), one_smul], fun S hS K x => ?_⟩⟩
  · refine Filter.eventually_of_mem (isOpen_interior.mem_nhds (tk hq)) fun u hu => ?_
    have hu' := interior_subset hu
    have slope : ∀ x, hill (N' x) u = hill (N x) u := fun x => funext fun i => by
      rw [hill, hill, Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (isOpen_interior.mem_nhds hu) fun v hv => sameN x v (interior_subset hv))]
    have m := fun x => (same x u hu').1
    have b := fun x => (same x u hu').2.1
    have v := fun x => (same x u hu').2.2.1
    have f := fun x => (same x u hu').2.2.2.1
    have d := fun x => (same x u hu').2.2.2.2.1
    have e := fun x => sameN x u hu'
    simp only [total, times, m, b, v, f, d, e, slope, and_self]
  · obtain ⟨m, b, v, -, -, -, e⟩ := same x _ (sub hq)
    exact ⟨e, sameN x _ (sub hq), fun p => by simp only [ham, m, b, v]⟩
  · have a := fun q (hq : q ∈ S) => same x q (sub (hS hq))
    exact (obeys_same (fun q hq => (a q hq).1.symm) (fun q hq => (a q hq).2.1.symm) (fun q hq => (a q hq).2.2.1.symm) (fun q hq => (a q hq).2.2.2.1.symm) (fun q hq => (a q hq).2.2.2.2.1.symm) (fun q hq => (a q hq).2.2.2.2.2.1.symm)
      (fun q hq => (a q hq).2.2.2.2.2.2.symm) (fun q hq => by simp only [χ1 q (sub (hS hq)), one_smul]) K).mp

omit [DecidableEq ι] in
/-- A tube around a history that stays in `k` lies within the distance `R` of `k`. -/
theorem tube_near {T R : ℝ} (R0 : 0 < R) {k : Set (ι → ℝ)} {q : ℝ → ι → ℝ} (stays : ∀ s ∈ Icc 0 T, q s ∈ k) : tube T R q ⊆ Metric.cthickening R k := by
  rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
  refine Metric.mem_cthickening_of_dist_le _ (q s) R _ (stays s hs) ?_
  rw [mem_closedBall_zero_iff, abs_of_pos R0] at hx
  simpa [dist_eq_norm] using hx

/-- A state that obeys an equation on a set obeys it on every part of the set. -/
theorem obeys_less {L : Law ι W} {K : ℝ} {S S' : Set (ι → ℝ)} (sub : S' ⊆ S) {Ψ : (ι → ℝ) → W} (ob : Obeys L K S Ψ) : Obeys L K S' Ψ := fun f f₁ f₂ t =>
  ob f f₁ f₂ ⟨t.cont, t.cont₁, t.cont₂, fun q hq => t.zero q fun h => hq (sub h), fun i q hq => t.zero₁ i q fun h => hq (sub h), fun i j q hq => t.zero₂ i j q fun h => hq (sub h), t.slope, t.slope₁⟩

/-- **A family of histories for the equations of all places.** From each start in the closed and bounded set `Z` a history goes on for the time `T` and stays in the closed and bounded part `k` of `U`. Then these histories and packets along them can be chosen so that they depend continuously on the start, and they are also histories and packets for the laws that are smooth everywhere. -/
theorem family {L L' : Law ι W} {n : ℕ} (o : L'.Smooth n) {k : Set (ι → ℝ)} (alike : ∀ q ∈ k, Alike L L' q) {T : ℝ} (T0 : 0 ≤ T) {Z : Set ((ι → ℝ) × (ι → ℝ))} (hZ : IsCompact Z)
    (histories : ∀ z ∈ Z, ∃ q p, Motion L T q p ∧ q 0 = z.1 ∧ p 0 = z.2 ∧ ∀ s ∈ Icc 0 T, q s ∈ k) {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ q p M c A, Flows L' T Z q p M c A ∧ Begins Z M₀ q p M c A ∧ ∀ z ∈ Z, Motion L T (q z) (p z) ∧ Goes L T (q z) (p z) (M z) (c z) (A z) ∧ ∀ s ∈ Icc 0 T, q z s ∈ k := by
  obtain ⟨q, p, M, c, A, F, be⟩ := flows_starts o T0 hZ (fun z hz => by
    obtain ⟨q, p, y, a, b, stays⟩ := histories z hz
    exact ⟨q, p, motion_same (fun s hs => alike _ (stays s hs)) y, a, b⟩) even₀ wide
  refine ⟨q, p, M, c, A, F, be, fun z hz => ?_⟩
  obtain ⟨q', p', y, a, b, stays⟩ := histories z hz
  have one := motion_one o (F.moves z hz) (motion_same (fun s hs => alike _ (stays s hs)) y) ((be z hz).1.trans a.symm) ((be z hz).2.1.trans b.symm)
  have stays' : ∀ s ∈ Icc 0 T, q z s ∈ k := fun s hs => by rw [(one s hs).1]; exact stays s hs
  have back : ∀ s ∈ Icc 0 T, Alike L' L (q z s) := fun s hs => (alike _ (stays' s hs)).mono fun u h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩
  exact ⟨motion_same back (F.moves z hz), goes_same back (F.goes z hz), stays'⟩

/-- **Most of every state follows Schrödinger's equation: the sum.** There is one equation without time for each place `x`, with coefficients that are smooth on an open set `U`, and any lapse `N x` that is smooth there. `Z` is a closed and bounded set of starts (a place and a momentum of the heavy variables). From each of them a history that Hamilton's equations give goes on for the time `T` and stays in the closed and bounded part `k` of `U`.

Then there are packets along these histories and a number `D`, such that for every `K ≥ 1` and every state `Ψ` that obeys all the equations near `k`: take any finitely many starts of a grid in `Z`, and for each of them the error at any moment, that is the distance between what the state says about the content and the solution of Schrödinger's equation that starts with it. The squares of the errors, added up, are at most `D / K` times the whole of the state near `k`. -/
theorem places_most [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} (many : 3 * Fintype.card ι ≤ 2 * n) {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U)
    {T : ℝ} (T0 : 0 ≤ T) {Z : Set ((ι → ℝ) × (ι → ℝ))} (hZ : IsCompact Z) {k : Set (ι → ℝ)} (hk : IsCompact k) (histories : ∀ z ∈ Z, ∃ q p, Motion (total fun x => times (C x) (N x)) T q p ∧ q 0 = z.1 ∧ p 0 = z.2 ∧ ∀ s ∈ Icc 0 T, q s ∈ k)
    {R : ℝ} (R0 : 0 < R) (room : Metric.cthickening R k ⊆ U) {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ q p M c A, (∀ z ∈ Z, Motion (total fun x => times (C x) (N x)) T (q z) (p z) ∧ Goes (total fun x => times (C x) (N x)) T (q z) (p z) (M z) (c z) (A z) ∧ ∀ s ∈ Icc 0 T, q z s ∈ k) ∧ Begins Z M₀ q p M c A ∧
      ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, ContinuousOn Ψ U → (∀ x, Obeys (C x) K (Metric.cthickening R k) Ψ) →
        ∀ φ : (ι → ℝ) × (ι → ℝ) → ℝ → W, (∀ z ∈ Z, ContinuousOn (φ z) (Icc 0 T) ∧ (∀ s ∈ Ioo 0 T, HasDerivAt (φ z) (-(Complex.I • (∑ x, N x (q z s) • (C x).energy (q z s)) (φ z s))) s) ∧ φ z 0 = answer K R q p M c A Ψ z 0) →
          ∀ (a₀ k₀ : ι → ℝ) (G : Finset ((ι → ℤ) × (ι → ℤ))), (∀ x ∈ G, start K R a₀ k₀ x ∈ Z) → ∀ t : (ι → ℤ) × (ι → ℤ) → ℝ, (∀ x ∈ G, t x ∈ Icc 0 T) →
            ∑ x ∈ G, ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) (t x) - φ (start K R a₀ k₀ x) (t x)‖ ^ 2 ≤ D / K * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
  have cB : IsCompact (Metric.cthickening R k) := hk.cthickening
  obtain ⟨C', N', o', self', sN', alike, at', state⟩ := stand_ins_in Uo o self sN cB room
  have sub : k ⊆ Metric.cthickening R k := Metric.self_subset_cthickening k
  have so' := total_smooth fun x => times_smooth (o' x) (sN' x)
  obtain ⟨q, p, M, c, A, F, be, good⟩ := family so' (fun u hu => alike u (sub hu)) T0 hZ histories even₀ wide
  have tubes : ∀ z ∈ Z, tube T R (q z) ⊆ Metric.cthickening R k := fun z hz => tube_near R0 (good z hz).2.2
  have selfT : ∀ q x y, ⟪(total fun x => times (C' x) (N' x)).energy q x, y⟫_ℂ = ⟪x, (total fun x => times (C' x) (N' x)).energy q y⟫_ℂ := fun q => sum_self (fun x => self' x q) fun x => N' x q
  obtain ⟨D, D0, h⟩ := errors so' selfT many T0 R0 F wide be
  refine ⟨q, p, M, c, A, good, be, D, D0, fun K K1 Ψ cΨ ob φ hφ a₀ k₀ G hG t ht => ?_⟩
  obtain ⟨Ψ', cΨ', same, ob'⟩ := state Ψ cΨ
  have same' : ∀ z ∈ Z, ∀ s ∈ Icc 0 T, answer K R q p M c A Ψ' z s = answer K R q p M c A Ψ z s := fun z hz s hs => (seen_same R0 K (fun u hu => same u (tubes z hz hu)) hs).1
  have I : ∫ q in Metric.cthickening R k, ‖Ψ' q‖ ^ 2 = ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := setIntegral_congr_fun cB.measurableSet fun u hu => by simp only [same u hu]
  have all : Obeys (total fun x => times (C' x) (N' x)) K (Metric.cthickening R k) Ψ' := total_obeys (fun x => times_smooth (o' x) (sN' x)) cB cΨ' fun x => times_obeys (o' x).even ((sN' x).of_le (by exact_mod_cast (by omega : 2 ≤ n + 3))) (ob' _ subset_rfl K x (ob x))
  have main := h K K1 Ψ' cΨ' _ cB.measurableSet ((by fun_prop : Continuous fun q => ‖Ψ' q‖ ^ 2).continuousOn.integrableOn_compact cB) (fun z hz => ⟨tubes z hz, obeys_less (tubes z hz) all⟩) φ (fun z hz => ?_) a₀ k₀ G hG t ht
  · rw [I] at main
    refine (Finset.sum_le_sum fun x hx => ?_).trans main
    rw [same' _ (hG x hx) _ (ht x hx)]
  · obtain ⟨f₁, f₂, f₃⟩ := hφ z hz
    refine ⟨f₁, fun s hs => ?_, by rw [same' z hz 0 ⟨le_rfl, T0⟩]; exact f₃⟩
    have e : (total fun x => times (C' x) (N' x)).energy (q z s) = ∑ x, N x (q z s) • (C x).energy (q z s) := Finset.sum_congr rfl fun x _ => by
      obtain ⟨a, b, -⟩ := at' _ (sub ((good z hz).2.2 s (Ioo_subset_Icc_self hs))) x
      simp only [times, a, b]
    rw [e]
    exact f₂ s hs

/-- **Near every history there are enough starts.** Take one history that the equations of all places allow and that stays in `U` for the time `T`. Then from every start in some ball around its start a history goes on for the time `T`, and all of them stay in one closed and bounded part of `U`. So the closed and bounded set of starts in `places_most` can be a whole ball. -/
theorem starts_near [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U)
    {T : ℝ} (T0 : 0 ≤ T) {q₀ p₀ : ℝ → ι → ℝ} (y : Motion (total fun x => times (C x) (N x)) T q₀ p₀) (inside : ∀ s ∈ Icc 0 T, q₀ s ∈ U) :
    ∃ δ, 0 < δ ∧ ∃ k, IsCompact k ∧ k ⊆ U ∧ ∀ z ∈ Metric.closedBall (q₀ 0, p₀ 0) δ, ∃ q p, Motion (total fun x => times (C x) (N x)) T q p ∧ q 0 = z.1 ∧ p 0 = z.2 ∧ ∀ s ∈ Icc 0 T, q s ∈ k := by
  have path : IsCompact (q₀ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn y.cont
  obtain ⟨ε, ε0, hε⟩ := path.exists_cthickening_subset_open Uo (image_subset_iff.mpr inside)
  have ck : IsCompact (Metric.cthickening ε (q₀ '' Icc 0 T)) := path.cthickening
  obtain ⟨C', N', o', -, sN', alike, -, -⟩ := stand_ins_in Uo o self sN ck hε
  have here : ∀ s ∈ Icc 0 T, q₀ s ∈ Metric.cthickening ε (q₀ '' Icc 0 T) := fun s hs => Metric.self_subset_cthickening _ (mem_image_of_mem q₀ hs)
  obtain ⟨δ, δ0, q, p, h, -, -⟩ := near_starts (total_smooth fun x => times_smooth (o' x) (sN' x)) T0 (motion_same (fun s hs => alike _ (here s hs)) y) ε0
  refine ⟨δ, δ0, _, ck, hε, fun z hz => ?_⟩
  obtain ⟨y', a, b, near⟩ := h z hz
  have stays : ∀ s ∈ Icc 0 T, q z s ∈ Metric.cthickening ε (q₀ '' Icc 0 T) := fun s hs => Metric.mem_cthickening_of_dist_le _ (q₀ s) ε _ (mem_image_of_mem q₀ hs) (by rw [dist_eq_norm]; exact (near s hs).1)
  exact ⟨q z, p z, motion_same (fun s hs => (alike _ (stays s hs)).mono fun u h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩) y', a, b, stays⟩

/-- **Most of every state follows Schrödinger's equation.** The equations, the lapses, the starts `Z` and the packets are as in `places_most`. There is a number `D` such that for every `K ≥ 1`, every state that obeys the equations of all places, and every `r > 0`: take any finitely many starts of a grid in `Z` from which the content does *not* follow Schrödinger's equation with the relative error `r / √K` for the time `T`. What the state says at these starts, squared and added up, is at most `D / r²` times the whole of the state near `k`. -/
theorem places_few [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} (many : 3 * Fintype.card ι ≤ 2 * n) {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U)
    {T : ℝ} (T0 : 0 ≤ T) {Z : Set ((ι → ℝ) × (ι → ℝ))} (hZ : IsCompact Z) {k : Set (ι → ℝ)} (hk : IsCompact k) (histories : ∀ z ∈ Z, ∃ q p, Motion (total fun x => times (C x) (N x)) T q p ∧ q 0 = z.1 ∧ p 0 = z.2 ∧ ∀ s ∈ Icc 0 T, q s ∈ k)
    {R : ℝ} (R0 : 0 < R) (room : Metric.cthickening R k ⊆ U) {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ q p M c A, (∀ z ∈ Z, Motion (total fun x => times (C x) (N x)) T (q z) (p z) ∧ Goes (total fun x => times (C x) (N x)) T (q z) (p z) (M z) (c z) (A z) ∧ ∀ s ∈ Icc 0 T, q z s ∈ k) ∧ Begins Z M₀ q p M c A ∧
      ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, ContinuousOn Ψ U → (∀ x, Obeys (C x) K (Metric.cthickening R k) Ψ) →
        ∀ r, 0 < r → ∀ (a₀ k₀ : ι → ℝ) (G : Finset ((ι → ℤ) × (ι → ℤ))), (∀ x ∈ G, start K R a₀ k₀ x ∈ Z ∧ ¬Schrodinger (fun s => ∑ y, N y (q (start K R a₀ k₀ x) s) • (C y).energy (q (start K R a₀ k₀ x) s)) T (r / √K) (answer K R q p M c A Ψ (start K R a₀ k₀ x))) →
          ∑ x ∈ G, ‖answer K R q p M c A Ψ (start K R a₀ k₀ x) 0‖ ^ 2 ≤ D / r ^ 2 * ∫ q in Metric.cthickening R k, ‖Ψ q‖ ^ 2 := by
  obtain ⟨q, p, M, c, A, good, be, D, D0, h⟩ := places_most Uo many o self sN T0 hZ hk histories R0 room even₀ wide
  refine ⟨q, p, M, c, A, good, be, D, D0, fun K K1 Ψ cΨ ob r r0 a₀ k₀ G hG => ?_⟩
  have kU : k ⊆ U := (Metric.self_subset_cthickening k).trans room
  have sol : ∀ z ∈ Z, ∃ φ : ℝ → W, φ 0 = answer K R q p M c A Ψ z 0 ∧ Continuous φ ∧ ∀ s ∈ Icc 0 T, HasDerivAt φ (-(Complex.I • (∑ x, N x (q z s) • (C x).energy (q z s)) (φ s))) s := fun z hz => by
    obtain ⟨y, -, stays⟩ := good z hz
    exact evolves T0 (continuousOn_finset_sum _ fun x _ => (((sN x).continuousOn.comp y.cont fun s hs => kU (stays s hs))).smul ((o x).energy.continuousOn.comp y.cont fun s hs => kU (stays s hs))) _
  choose! φ f₁ f₂ f₃ using sol
  refine few_bad (by linarith) r0 (x := fun x => answer K R q p M c A Ψ (start K R a₀ k₀ x)) (φ := fun x => φ (start K R a₀ k₀ x)) (h K K1 Ψ cΨ ob φ (fun z hz => ⟨(f₂ z hz).continuousOn, fun s hs => f₃ z hz s (Ioo_subset_Icc_self hs), f₁ z hz⟩) a₀ k₀ G fun x hx => (hG x hx).1) T0 subset_rfl fun x hx => ?_
  obtain ⟨hz, no⟩ := hG x hx
  by_contra all
  push_neg at all
  exact no ⟨φ _, (f₂ _ hz).continuousOn, fun s hs => f₃ _ hz s (Ioo_subset_Icc_self hs), f₁ _ hz, all⟩
end

#print axioms errors
#print axioms stand_ins_in
#print axioms tube_near
#print axioms obeys_less
#print axioms family
#print axioms places_most
#print axioms starts_near
#print axioms places_few
end Moststates
