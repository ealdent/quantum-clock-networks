import Anytrue
import Anygoes
import Anylapse

/- **A state that obeys the equation at every place contains whole histories of relativity.**

Relativity has one equation without time for each place. They say two things about a universe. The heavy variables move by Hamilton's equations, for any choice of the lapse at each place. And Hamilton's function is zero at each place, at every moment.

**What is proved.** Let a state obey the equations of all places on an open set of the heavy variables. The equations can have any coefficients that are smooth there.
1. Take any choice of lapses and any history that Hamilton's equations give for it. There is a packet along the history, and what the state says about the content follows Schrödinger's equation. The energy at each place counts with the lapse there (`places_time`).
2. If Hamilton's function is not zero at some place and at some moment of this history, then the answer is small at every moment, also at those at which all the equations hold (`whole_story`, and the second part of `places_time`). So the state does not only contain moments that relativity allows. It contains whole histories that it allows.

The second point matters on a space with finitely many places. There Hamilton's equations do not always keep all the equations true. The histories for which they do not are left out by the state.

**What this does not show.** It is not shown that such states exist. If only few histories keep all the equations true, then such a state has little to say, and that can be a serious restriction on a lattice. The bound in the second point has one factor `1 / √K` against the neighbours of the answer, and not any power as in `Anytrue.any_true`. -/
namespace Wholestory
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Historywave Anylaw Anyhistory Anyevolution Anypart Anylapse Anytrue Anygoes Strongweak

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {X : Type*} [Fintype X]

/-- The energy of all places together, each with its lapse, is self-adjoint. -/
theorem sum_self {h : X → W →L[ℂ] W} (self : ∀ x u v, ⟪h x u, v⟫_ℂ = ⟪u, h x v⟫_ℂ) (N : X → ℝ) (u v : W) : ⟪(∑ x, N x • h x) u, v⟫_ℂ = ⟪u, (∑ x, N x • h x) v⟫_ℂ := by
  rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun x _ => real_self (self x) (N x) u v

/-- **A state that obeys all the equations contains only whole histories.** Take any choice of lapses and a history for it, with a packet. Suppose that at some moment `t` Hamilton's function of some place `x` has the value `E`, and `E` is not zero. Then at every moment `s` of the history the answer is at most `D / √K` times the neighbours, and a part that falls with powers of `1 / √K`. -/
theorem whole_story [CompleteSpace W] (n : ℕ) {C : X → Law ι W} (o : ∀ x, (C x).Smooth n) (self : ∀ x q u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiff ℝ (n + 3 : ℕ) (N x))
    {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (y : Motion (total fun x => times (C x) (N x)) T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes (total fun x => times (C x) (N x)) T q₀ p M c A) :
    ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → (∀ x, Obeys (C x) K (tube T R q₀) Ψ) →
      ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ s l‖ ≤ B) → ∀ w, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ w) →
      ∀ x, ∀ t ∈ Icc 0 T, ham (C x) (p t) (q₀ t) ≠ 0 → ∀ s ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ s‖ ≤ D / √K * B + D / √K ^ (n + 1) * w + D / (|ham (C x) (p t) (q₀ t)| * √K) ^ (n + 1) * w := by
  obtain ⟨D, D0, h⟩ := many_times n o self sN T0 R0 y g
  choose D' D0' h' using fun x => any_true (W := W) (o x) R0 (Look.of y g) c A
  have cH : ContinuousOn (fun s => ∑ x, N x (q₀ s) • (C x).energy (q₀ s)) (Icc 0 T) :=
    continuousOn_finset_sum _ fun x _ => ((sN x).continuous.comp_continuousOn y.cont).smul ((o x).energy.continuous.comp_continuousOn y.cont)
  have S0 : 0 ≤ ∑ x, D' x := Finset.sum_nonneg fun x _ => D0' x
  refine ⟨2 * D + ∑ x, D' x, by positivity, fun K K1 Ψ cΨ so B B0 hB w hw x t ht z s hs => ?_⟩
  have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
  have w0 : 0 ≤ w := (Everyhistory.weight_nonneg K R q₀ M c Ψ 0).trans (hw 0 ⟨le_rfl, T0⟩)
  obtain ⟨φ, φ0, cφ, dφ⟩ := evolves T0 cH (told K R q₀ p M c A Ψ 0)
  have near := h K K1 Ψ cΨ so B B0 hB w hw φ cφ.continuousOn (fun s hs => dφ s (Ioo_subset_Icc_self hs)) φ0
  have keep : ∀ s ∈ Icc 0 T, ‖φ s‖ = ‖φ 0‖ := fun s hs => keeps (H := fun s => ∑ x, N x (q₀ s) • (C x).energy (q₀ s)) (fun s _ => sum_self (fun x => self x (q₀ s)) fun x => N x (q₀ s)) cφ.continuousOn (fun s hs => dφ s (Ioo_subset_Icc_self hs)) hs
  have a : ‖told K R q₀ p M c A Ψ s‖ ≤ ‖φ s‖ + ‖told K R q₀ p M c A Ψ s - φ s‖ := by
    have := norm_add_le (φ s) (told K R q₀ p M c A Ψ s - φ s)
    rwa [add_sub_cancel] at this
  have b : ‖φ t‖ ≤ ‖told K R q₀ p M c A Ψ t‖ + ‖told K R q₀ p M c A Ψ t - φ t‖ := by
    have := norm_sub_le (told K R q₀ p M c A Ψ t) (told K R q₀ p M c A Ψ t - φ t)
    rwa [sub_sub_cancel] at this
  have e := h' x K K1 Ψ cΨ (so x) t ht z
  have a0 : 0 < |ham (C x) (p t) (q₀ t)| := abs_pos.mpr z
  have single : D' x ≤ 2 * D + ∑ x, D' x := (Finset.single_le_sum (f := D') (fun x _ => D0' x) (Finset.mem_univ x)).trans (by linarith)
  have e' : D' x / (|ham (C x) (p t) (q₀ t)| * √K) ^ (n + 1) * weight K R q₀ M c Ψ t ≤ (2 * D + ∑ x, D' x) / (|ham (C x) (p t) (q₀ t)| * √K) ^ (n + 1) * w := by
    have := hw t ht
    have := Everyhistory.weight_nonneg K R q₀ M c Ψ t
    gcongr
  have two : 2 * (D / √K * B + D / √K ^ (n + 1) * w) ≤ (2 * D + ∑ x, D' x) / √K * B + (2 * D + ∑ x, D' x) / √K ^ (n + 1) * w := by
    have : 2 * (D / √K * B + D / √K ^ (n + 1) * w) = 2 * D / √K * B + 2 * D / √K ^ (n + 1) * w := by ring
    rw [this]
    gcongr <;> linarith
  have k : ‖φ s‖ = ‖φ t‖ := (keep s hs).trans (keep t ht).symm
  linarith [near s hs, near t ht]

/-! ### On an open set -/

/-- Smooth laws and smooth lapses everywhere that do the same as the given ones on an open set `U`, as far as the history and the tube around it are concerned. -/
theorem stand_ins {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U)
    {T R : ℝ} {q₀ : ℝ → ι → ℝ} (cq : ContinuousOn q₀ (Icc 0 T)) (inside : tube T R q₀ ⊆ U) :
    ∃ (C' : X → Law ι W) (N' : X → (ι → ℝ) → ℝ), (∀ x, (C' x).Smooth n) ∧ (∀ x q u v, ⟪(C' x).energy q u, v⟫_ℂ = ⟪u, (C' x).energy q v⟫_ℂ) ∧ (∀ x, ContDiff ℝ (n + 3 : ℕ) (N' x))
      ∧ (∀ s ∈ Icc 0 T, Alike (total fun x => times (C x) (N x)) (total fun x => times (C' x) (N' x)) (q₀ s))
      ∧ (∀ s ∈ Icc 0 T, ∀ x, (C' x).energy (q₀ s) = (C x).energy (q₀ s) ∧ N' x (q₀ s) = N x (q₀ s) ∧ ∀ p, ham (C' x) p (q₀ s) = ham (C x) p (q₀ s))
      ∧ ∀ Ψ : (ι → ℝ) → W, ContinuousOn Ψ U → ∃ Ψ' : (ι → ℝ) → W, Continuous Ψ' ∧ (∀ q ∈ tube T R q₀, Ψ' q = Ψ q) ∧ ∀ K x, Obeys (C x) K (tube T R q₀) Ψ → Obeys (C' x) K (tube T R q₀) Ψ' := by
  obtain ⟨k, kc, tk, kU⟩ := exists_compact_between (Historywave.tube (R := R) cq) Uo inside
  have sub : tube T R q₀ ⊆ k := fun q hq => interior_subset (tk hq)
  choose C' o' same self' _ using fun x => whole Uo kc kU (o x)
  choose N' sN' sameN using fun x => extend Uo kc kU (sN x)
  obtain ⟨χ, k', sχ, χ1, kc', kU', z⟩ := cut Uo kc kU 1
  refine ⟨C', N', o', fun x => self' x (self x), sN', fun s hs => ?_, fun s hs x => ?_, fun Ψ cΨ => ⟨fun q => χ q • Ψ q, glue Uo kc' kU' (sχ.continuous.continuousOn.smul cΨ) fun q hq => by rw [z q hq, zero_smul], fun q hq => by simp only [χ1 q (sub hq), one_smul], fun K x => ?_⟩⟩
  · refine Filter.eventually_of_mem (isOpen_interior.mem_nhds (tk (path_in hs))) fun u hu => ?_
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
  · have hq := sub (path_in (R := R) hs)
    obtain ⟨m, b, v, -, -, -, e⟩ := same x _ hq
    exact ⟨e, sameN x _ hq, fun p => by simp only [ham, m, b, v]⟩
  · have a := fun q (hq : q ∈ tube T R q₀) => same x q (sub hq)
    exact (obeys_same (fun q hq => (a q hq).1.symm) (fun q hq => (a q hq).2.1.symm) (fun q hq => (a q hq).2.2.1.symm) (fun q hq => (a q hq).2.2.2.1.symm) (fun q hq => (a q hq).2.2.2.2.1.symm) (fun q hq => (a q hq).2.2.2.2.2.1.symm)
      (fun q hq => (a q hq).2.2.2.2.2.2.symm) (fun q hq => by simp only [χ1 q (sub hq), one_smul]) K).mp

/-- **Time in a state that obeys the equation of every place.** `U` is an open set of the heavy variables, `C x` the equation of the place `x` with coefficients that are smooth on `U`, and `N x` any lapse that is smooth on `U`. Take any history that Hamilton's equations give for these lapses and that stays in `U`, and any start width. Then there is a packet along the history. For every state that is continuous on `U` and obeys all the equations near the history, what it says about the content follows Schrödinger's equation with the energy `∑ x, N x • energy x`. -/
theorem places_time [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ) {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U)
    {T : ℝ} (T0 : 0 ≤ T) {q₀ p : ℝ → ι → ℝ} (y : Motion (total fun x => times (C x) (N x)) T q₀ p) (inside : ∀ s ∈ Icc 0 T, q₀ s ∈ U)
    {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ M c A, M 0 = M₀ ∧ c 0 = 1 ∧ (∀ s, c s ≠ 0) ∧ A 0 = 0 ∧ Goes (total fun x => times (C x) (N x)) T q₀ p M c A ∧ (∃ R₀, 0 < R₀ ∧ ∀ R, 0 < R → R ≤ R₀ → tube T R q₀ ⊆ U) ∧
      ∀ R, 0 < R → tube T R q₀ ⊆ U → ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, ContinuousOn Ψ U → (∀ x, Obeys (C x) K (tube T R q₀) Ψ) →
        ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ s l‖ ≤ B) → ∀ w, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ w) →
        (∀ φ : ℝ → W, ContinuousOn φ (Icc 0 T) → (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • (∑ x, N x (q₀ s) • (C x).energy (q₀ s)) (φ s))) s) → φ 0 = told K R q₀ p M c A Ψ 0 →
          ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ t - φ t‖ ≤ D / √K * B + D / √K ^ (n + 1) * w)
        ∧ ∀ x, ∀ t ∈ Icc 0 T, ham (C x) (p t) (q₀ t) ≠ 0 → ∀ s ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ s‖ ≤ D / √K * B + D / √K ^ (n + 1) * w + D / (|ham (C x) (p t) (q₀ t)| * √K) ^ (n + 1) * w := by
  obtain ⟨R₀, R₀0, hR₀⟩ := room Uo y.cont inside
  obtain ⟨C₀, N₀, o₀, -, sN₀, e₀, -, -⟩ := stand_ins Uo o self sN y.cont (hR₀ R₀ R₀0 le_rfl)
  obtain ⟨M, c, A, M0, c0, cn, A0, g₀⟩ := goes_exist (total_smooth fun x => times_smooth (o₀ x) (sN₀ x)) T0 (motion_same e₀ y) even₀ wide
  have g := goes_same (fun s hs => (e₀ s hs).mono fun u h => ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩) g₀
  refine ⟨M, c, A, M0, c0, cn, A0, g, ⟨R₀, R₀0, hR₀⟩, fun R R0 hR => ?_⟩
  obtain ⟨C', N', o', self', sN', e, at', state⟩ := stand_ins Uo o self sN y.cont hR
  have y' := motion_same e y
  have g' := goes_same e g
  obtain ⟨D₁, D₁0, h₁⟩ := many_times n o' self' sN' T0 R0 y' g'
  obtain ⟨D₂, D₂0, h₂⟩ := whole_story n o' self' sN' T0 R0 y' g'
  refine ⟨D₁ + D₂, by positivity, fun K K1 Ψ cΨ so B B0 hB w hw => ?_⟩
  obtain ⟨Ψ', cΨ', same, ob⟩ := state Ψ cΨ
  have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
  have w0 : 0 ≤ w := (Everyhistory.weight_nonneg K R q₀ M c Ψ 0).trans (hw 0 ⟨le_rfl, T0⟩)
  have z := fun s (hs : s ∈ Icc 0 T) => seen_same (p := p) (M := M) (c := c) (A := A) R0 K same hs
  have hB' : ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ' s l‖ ≤ B := fun s hs l hl => by rw [(z s hs).2.1 l]; exact hB s hs l hl
  have hw' : ∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ' s ≤ w := fun s hs => by rw [(z s hs).2.2]; exact hw s hs
  refine ⟨fun φ cφ dφ start t ht => ?_, fun x t ht n0 s hs => ?_⟩
  · rw [← (z t ht).1]
    refine (h₁ K K1 Ψ' cΨ' (fun x => ob K x (so x)) B B0 hB' w hw' φ cφ (fun s hs => ?_) (by rw [(z 0 ⟨le_rfl, T0⟩).1]; exact start) t ht).trans ?_
    · have : ∀ x, N' x (q₀ s) • (C' x).energy (q₀ s) = N x (q₀ s) • (C x).energy (q₀ s) := fun x => by
        obtain ⟨a, b, -⟩ := at' s (Ioo_subset_Icc_self hs) x
        rw [a, b]
      simp only [this]
      exact dφ s hs
    · gcongr <;> linarith
  · rw [← (z s hs).1]
    have same' := (at' t ht x).2.2 (p t)
    have := h₂ K K1 Ψ' cΨ' (fun x => ob K x (so x)) B B0 hB' w hw' x t ht (by rw [same']; exact n0) s hs
    rw [same'] at this
    have a0 : 0 < |ham (C x) (p t) (q₀ t)| := abs_pos.mpr n0
    refine this.trans ?_
    gcongr <;> linarith

#print axioms sum_self
#print axioms whole_story
#print axioms stand_ins
#print axioms places_time
end Wholestory
