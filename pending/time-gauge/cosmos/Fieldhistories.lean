import Everyfield
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/- **A history of a universe with one size and interacting fields ends only where the range of sizes ends.**

The universe has one size `a = q 0` and a field `q x.succ` at each of `n` places (`Everyfield`). Hamilton's function is `N (-(p 0)² + ∑ p_x² + V)`, where `V` is the energy of the fields and `N` the lapse. Between the sizes `α` and `β` the energy is at least `v > 0`, the lapse is positive and changes at most by the factor `C₂`, and both change with the size at most at the rate `C₁` (`Tame`). Hamilton's rule is true at the start up to `δ`, with `C₂ δ < v`.

**What is proved.** Let the sizes of a history stay between `α` and `β`. Then no field changes by more than `β - α`, and the momenta stay below a number that is the same for all histories with these starts (`bounds`). The size changes at least with the speed `least > 0`, so the history is not longer than `(β - α) / least` (`short`). A history can only stop at an end of the range of sizes: from each start it lasts for any given time `T`, or it comes before that to the size `β` while space grows, or to the size `α` while space shrinks (`ends`). Space grows at all moments or shrinks at all moments (`way_kept`), and no history with the same start stays longer between `α` and `β` (`last`). Because of the least speed it always comes to this end, in a time of at most `(β - α) / least` (`reaches`). For a flat universe of relativity with a positive energy of empty space and fields on a lattice, all that is asked is true for any range of sizes, and the numbers are given (`relativity_reaches`).

The first part is for any law: a history goes on as long as it stays in a closed and bounded set (`goes_on`).

**What this does not show.** Nothing is said about a history after it comes to the end of the range. The bounds depend on the range and can become infinite if the range grows without limit. For a given range, Hamilton's rule may be broken only by a small `δ`; in relativity `δ` has to be smaller than `exp (6 α - 3 (β - α)) Λ`. The number of places is finite, and `V`, `N` and the energy of the content are smooth on the whole space. Quantum states do not appear here. -/
namespace Fieldhistories
open Set Topology Function Historywave Movingwave Anylaw Anyhistory Anylapse Mostgood Everyfield Familypackets

/-! ### Part A. A history of any law goes on until it leaves a closed and bounded set -/

section Any
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **A history goes on as long as it stays in a closed and bounded set.** For every start in `k` with a momentum of at most `b` and every time `T` there are two cases. The history lasts for the time `T` in `k` with momenta of at most `b`. Or there is a moment `t` before `T` up to which this is so, and right after `t` it is not so. -/
theorem goes_on {L : Law ι W} {m : ℕ} (o : L.Smooth m) {k : Set (ι → ℝ)} (hk : IsCompact k) {b : ℝ} {z : (ι → ℝ) × (ι → ℝ)} (z₁ : z.1 ∈ k) (z₂ : ‖z.2‖ ≤ b) {T : ℝ} (T0 : 0 ≤ T) :
    z ∈ Lasts L T k b ∨ ∃ t ∈ Ico 0 T, ∃ q p, Motion L t q p ∧ q 0 = z.1 ∧ p 0 = z.2 ∧ (∀ s ∈ Icc 0 t, q s ∈ k ∧ ‖p s‖ ≤ b) ∧ ¬∀ᶠ s in 𝓝[>] t, q s ∈ k ∧ ‖p s‖ ≤ b := by
  obtain ⟨B, hB⟩ := hk.isBounded.exists_norm_le
  obtain ⟨R, hR⟩ : ∃ R, R = max (max B b) 0 := ⟨_, rfl⟩
  have R0 : 0 ≤ R := hR ▸ le_max_right _ _
  obtain ⟨l, l0, lip⟩ := field_lip o R
  obtain ⟨y, cy, y0, dy⟩ := solution (f := fun x => field L (clips R x)) l0 (fun x w =>
    (lip _ (mem_closedBall_zero_iff.mpr (clips_le R0 x)) _ (mem_closedBall_zero_iff.mpr (clips_le R0 w))).trans (mul_le_mul_of_nonneg_left (clips_near _ x w) l0.le)) T0 z
  obtain ⟨S, hS⟩ : ∃ S : Set ((ι → ℝ) × (ι → ℝ)), S = {x | x.1 ∈ k ∧ ‖x.2‖ ≤ b} := ⟨_, rfl⟩
  have cS : IsClosed S := by
    rw [hS]
    exact (hk.isClosed.preimage continuous_fst).inter (isClosed_le continuous_snd.norm continuous_const)
  have mo : ∀ t ≤ T, (∀ s ∈ Icc 0 t, y s ∈ S) → Motion L t (fun s => (y s).1) fun s => (y s).2 := fun t ht h => motion_iff.mpr fun s hs => by
    have i := h s hs
    rw [hS] at i
    have e : clips R (y s) = y s := clips_is (by
      rw [Prod.norm_def, hR]
      exact (max_le_max (hB _ i.1) i.2).trans (le_max_left _ _))
    have d := dy s ⟨hs.1, hs.2.trans ht⟩
    rw [e] at d
    exact d
  by_contra no
  push_neg at no
  obtain ⟨no₁, no₂⟩ := no
  have all : Icc 0 T ⊆ {t | ∀ l ∈ Icc (0 : ℝ) 1, y (l * t) ∈ S} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
    · refine IsClosed.inter ?_ isClosed_Icc
      have e : {t | ∀ l ∈ Icc (0 : ℝ) 1, y (l * t) ∈ S} = ⋂ l ∈ Icc (0 : ℝ) 1, (fun t => y (l * t)) ⁻¹' S := by ext t; simp
      rw [e]
      exact isClosed_biInter fun l _ => cS.preimage (cy.comp (continuous_const.mul continuous_id))
    · intro l _
      rw [mul_zero, y0, hS]
      exact ⟨z₁, z₂⟩
    · rintro t ⟨ht, hT⟩ t' ht'
      have h : ∀ s ∈ Icc 0 t, y s ∈ S := fun s hs => by
        rcases hT.1.eq_or_lt with e | pos
        · have := ht 0 ⟨le_rfl, zero_le_one⟩
          rwa [zero_mul, ← le_antisymm (e ▸ hs.2) hs.1] at this
        · have := ht (s / t) ⟨div_nonneg hs.1 pos.le, (div_le_one pos).mpr hs.2⟩
          rwa [div_mul_cancel₀ _ pos.ne'] at this
      have ev := no₂ t hT _ _ (mo t hT.2.le h) (by rw [y0]) (by rw [y0]) (fun s hs => by have := h s hs; rwa [hS] at this)
      obtain ⟨u, hu, sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ev
      refine ⟨min u t', fun l hl => ?_, lt_min hu ht', min_le_right _ _⟩
      have pos : 0 ≤ min u t' := hT.1.trans (lt_min hu ht').le
      rcases le_or_gt (l * min u t') t with c | c
      · exact h _ ⟨mul_nonneg hl.1 pos, c⟩
      · rw [hS]
        exact sub ⟨c, (mul_le_of_le_one_left pos hl.2).trans (min_le_left _ _)⟩
  have h : ∀ s ∈ Icc 0 T, y s ∈ S := fun s hs => by simpa using all hs 1 ⟨zero_le_one, le_rfl⟩
  exact no₁ ⟨_, _, mo T le_rfl h, by rw [y0], by rw [y0], fun s hs => by have := h s hs; rwa [hS] at this⟩

end Any

/-- If one function changes at each moment at most as fast as another one grows, then this is so for the whole time. -/
theorem slower {T : ℝ} {f g f' g' : ℝ → ℝ} (df : ∀ s ∈ Icc 0 T, HasDerivAt f (f' s) s) (dg : ∀ s ∈ Icc 0 T, HasDerivAt g (g' s) s) (le : ∀ s ∈ Icc 0 T, |f' s| ≤ g' s) {s : ℝ} (hs : s ∈ Icc 0 T) : |f s - f 0| ≤ g s - g 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hs.1.trans hs.2⟩
  have up : ∀ {h h' : ℝ → ℝ}, (∀ s ∈ Icc 0 T, HasDerivAt h (h' s) s) → (∀ s ∈ Icc 0 T, 0 ≤ h' s) → h 0 ≤ h s := fun dh pos =>
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T) (fun s hs => (dh s hs).continuousAt.continuousWithinAt) (fun s hs => (dh s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(dh s (interior_subset hs)).deriv]; exact pos s (interior_subset hs)) h0 hs hs.1
  have a := up (fun s hs => (dg s hs).sub (df s hs)) fun s hs => sub_nonneg.mpr (abs_le.mp (le s hs)).2
  have b := up (fun s hs => (dg s hs).add (df s hs)) fun s hs => by linarith [(abs_le.mp (le s hs)).1]
  simp only [Pi.sub_apply, Pi.add_apply] at a b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Part B. Bounds along a history -/

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **What is asked of the energy `V` of the fields and of the lapse `N`** for the sizes from `α` to `β`. The energy is at least `v`. The lapse is positive, and it changes at most by the factor `C₂`. With the size both change at most at the rate `C₁`. -/
structure Tame (V N : (Fin (n + 1) → ℝ) → ℝ) (α β v C₁ C₂ : ℝ) : Prop where
  low : ∀ q, q 0 ∈ Icc α β → v ≤ V q
  rate : ∀ q, q 0 ∈ Icc α β → |hill V q 0| ≤ C₁ * V q
  pos : ∀ q, q 0 ∈ Icc α β → 0 < N q
  pace : ∀ q q', q 0 ∈ Icc α β → q' 0 ∈ Icc α β → N q ≤ C₂ * N q'
  lapse : ∀ q, q 0 ∈ Icc α β → |hill N q 0| ≤ C₁ * N q

/-- The starts with a size from `α` to `β`, fields of at most `r` and momenta of at most `ρ`, for which Hamilton's rule is true up to `δ`. -/
def starts (V : (Fin (n + 1) → ℝ) → ℝ) (α β r ρ δ : ℝ) : Set ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) := {z | z.1 ∈ box α β r ∧ ∑ i, z.2 i ^ 2 ≤ ρ ^ 2 ∧ |-(z.2 0) ^ 2 + ∑ x : Fin n, z.2 x.succ ^ 2 + V z.1| ≤ δ}

/-- These are the starts of `Mostgood.Near`. -/
theorem starts_near (V : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (α β r ρ δ : ℝ) : Near (fun _ : Unit => law V E) (box α β r) ρ δ = starts V α β r ρ δ := by
  ext z
  simp [Near, starts, law_ham]

/-- The largest momentum: the one at the start times a number that depends on the range of the sizes. -/
noncomputable def most (α β v C₁ C₂ ρ δ : ℝ) : ℝ := ρ * Real.exp (C₁ / 2 * ((v + C₂ * δ) / (v - C₂ * δ)) * (β - α))

/-- The least speed of the size. -/
noncomputable def least (N : (Fin (n + 1) → ℝ) → ℝ) (α v C₂ δ : ℝ) : ℝ := N (fun _ => α) / C₂ * √(v - C₂ * δ)

theorem least_pos {V N : (Fin (n + 1) → ℝ) → ℝ} {α β v C₁ C₂ δ : ℝ} (αβ : α ≤ β) (t : Tame V N α β v C₁ C₂) (few : C₂ * δ < v) : 0 < C₂ ∧ 0 < least N α v C₂ δ := by
  have i : (fun _ : Fin (n + 1) => α) 0 ∈ Icc α β := ⟨le_rfl, αβ⟩
  have a := t.pos (fun _ => α) i
  have C0 : 0 < C₂ := by
    by_contra h
    nlinarith [t.pace (fun _ => α) (fun _ => α) i i]
  exact ⟨C0, mul_pos (div_pos a C0) (Real.sqrt_pos.mpr (by linarith))⟩

/-- Hamilton's equations, written out: the speed of each field and the force on the size. -/
theorem rates {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {T : ℝ} {q p : ℝ → Fin (n + 1) → ℝ} (y : Motion (timed V E N) T q p) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (∀ x : Fin n, HasDerivAt (fun s => q s x.succ) (N (q s) * p s x.succ) s) ∧
      HasDerivAt (fun s => p s 0) (-(1 / 2) * (N (q s) * hill V (q s) 0 + (-(p s 0) ^ 2 + ∑ x : Fin n, p s x.succ ^ 2 + V (q s)) * hill N (q s) 0)) s := by
  constructor
  · intro x
    refine (y.goes s hs x.succ).congr_deriv ?_
    have a : speed (timed V E N) (p s) (q s) x.succ = speed (times (law V E) N) (p s) (q s) x.succ := by simp [speed, timed, total]
    rw [a, speed_times]
    have b : speed (law V E) (p s) (q s) x.succ = p s x.succ := by
      show ∑ j, metric (q s) x.succ j * p s j + 0 = _
      rw [Finset.sum_eq_single x.succ (fun j _ h => by simp [metric, Ne.symm h]) fun h => absurd (Finset.mem_univ _) h]
      simp [metric, Fin.succ_ne_zero]
    rw [b]
  · refine (y.pushed s hs 0).congr_deriv ?_
    have a : ham (timed V E N) (p s) = ham (times (law V E) N) (p s) := funext fun q => by
      simp only [timed, ham_total, Fintype.sum_unique, ham_times]
    have b : hill (ham (law V E) (p s)) (q s) 0 = hill V (q s) 0 := by
      have e : ham (law V E) (p s) = fun q => (-(p s 0) ^ 2 + ∑ x : Fin n, p s x.succ ^ 2) + V q := funext fun q => law_ham V E (p s) q
      rw [hill, e, fderiv_const_add, hill]
    rw [a, hill_times (law_smooth sV sE) (sN.differentiable (by norm_cast; omega)), b, law_ham]

/-- **What Hamilton's rule says at each moment.** The momentum of the size is the largest one. Its square is at least `v - C₂ δ`, and the force on the size is at most a number times the lapse and this square. -/
theorem moment {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {α β v C₁ C₂ δ : ℝ} (tame : Tame V N α β v C₁ C₂) (v0 : 0 < v) (few : C₂ * δ < v)
    {T : ℝ} {q p : ℝ → Fin (n + 1) → ℝ} (y : Motion (timed V E N) T q p) (stays : ∀ s ∈ Icc 0 T, q s 0 ∈ Icc α β) (rule : |-(p 0 0) ^ 2 + ∑ x : Fin n, p 0 x.succ ^ 2 + V (q 0)| ≤ δ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    v - C₂ * δ ≤ p s 0 ^ 2 ∧ (∀ i, |p s i| ≤ |p s 0|) ∧
      |-(1 / 2) * (N (q s) * hill V (q s) 0 + (-(p s 0) ^ 2 + ∑ x : Fin n, p s x.succ ^ 2 + V (q s)) * hill N (q s) 0)| ≤ C₁ / 2 * ((v + C₂ * δ) / (v - C₂ * δ)) * (N (q s) * p s 0 ^ 2) := by
  have at0 := stays 0 ⟨le_rfl, hs.1.trans hs.2⟩
  have ats := stays s hs
  have N0 := tame.pos _ ats
  have V0 := tame.low _ ats
  obtain ⟨-, k⟩ := friedmann sV sE sN y hs
  obtain ⟨e, he⟩ : ∃ e, e = -(p s 0) ^ 2 + ∑ x : Fin n, p s x.succ ^ 2 + V (q s) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ x : Fin n, p s x.succ ^ 2 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e1 : |e| ≤ C₂ * δ := by
    have a : N (q s) * |e| ≤ N (q s) * (C₂ * δ) := by
      rw [← abs_of_pos N0, ← abs_mul, he, k, abs_mul, abs_of_pos N0, abs_of_pos (tame.pos _ at0)]
      have d : 0 ≤ δ := (abs_nonneg _).trans rule
      calc _ ≤ N (q 0) * δ := mul_le_mul_of_nonneg_left rule (tame.pos _ at0).le
        _ ≤ C₂ * N (q s) * δ := mul_le_mul_of_nonneg_right (tame.pace _ _ at0 ats) d
        _ = _ := by ring
    exact le_of_mul_le_mul_left a N0
  have e2 := abs_le.mp e1
  have he' : p s 0 ^ 2 = S + V (q s) - e := by rw [he, hS]; ring
  have g : v - C₂ * δ ≤ p s 0 ^ 2 := by linarith
  have g0 : 0 < v - C₂ * δ := by linarith
  refine ⟨g, fun i => ?_, ?_⟩
  · refine Fin.cases le_rfl (fun x => sq_le_sq.mp ?_) i
    have : p s x.succ ^ 2 ≤ S := hS ▸ Finset.single_le_sum (f := fun x : Fin n => p s x.succ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    linarith
  · have C0 : 0 ≤ C₁ := by
      by_contra h
      nlinarith [(abs_nonneg _).trans (tame.rate _ ats)]
    have c : V (q s) + |e| ≤ (v + C₂ * δ) / (v - C₂ * δ) * p s 0 ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ g0]
      nlinarith [abs_nonneg e]
    rw [← he, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num [abs_of_pos]]
    have f : |N (q s) * hill V (q s) 0 + e * hill N (q s) 0| ≤ C₁ * N (q s) * (V (q s) + |e|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos N0]
      nlinarith [mul_le_mul_of_nonneg_left (tame.rate _ ats) N0.le, mul_le_mul_of_nonneg_left (tame.lapse _ ats) (abs_nonneg e)]
    have h := mul_le_mul_of_nonneg_left c (mul_nonneg C0 N0.le)
    linarith

/-- The momentum of the size keeps its sign. -/
theorem sign {T : ℝ} {u : ℝ → ℝ} (cu : ContinuousOn u (Icc 0 T)) (no : ∀ s ∈ Icc 0 T, u s ≠ 0) (u0 : 0 < u 0) : ∀ s ∈ Icc 0 T, 0 < u s := fun s hs => by
  by_contra h
  obtain ⟨t, ht, e⟩ := isPreconnected_Icc.intermediate_value hs ⟨le_rfl, hs.1.trans hs.2⟩ cu ⟨not_lt.mp h, u0.le⟩
  exact no t ht e

/-- **The bounds along a history**, with the direction: `σ = 1` if the size grows and `σ = -1` if it shrinks. -/
theorem along_history {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {α β v C₁ C₂ r ρ δ : ℝ} (tame : Tame V N α β v C₁ C₂) (v0 : 0 < v) (few : C₂ * δ < v) (ρ0 : 0 ≤ ρ)
    {T : ℝ} {q p : ℝ → Fin (n + 1) → ℝ} (y : Motion (timed V E N) T q p) (stays : ∀ s ∈ Icc 0 T, q s 0 ∈ Icc α β) (from_ : (q 0, p 0) ∈ starts V α β r ρ δ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (way : 0 < -(σ * p 0 0)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (∀ x : Fin n, |q s x.succ| ≤ r + (β - α)) ∧ ‖p s‖ ≤ most α β v C₁ C₂ ρ δ ∧ least N α v C₂ δ ≤ σ * -(N (q s) * p s 0) ∧ least N α v C₂ δ * s ≤ σ * q s 0 - σ * q 0 0 := by
  obtain ⟨b₀, mom, rule⟩ := from_
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hs.1.trans hs.2⟩
  have αβ : α ≤ β := (stays 0 h0).1.trans (stays 0 h0).2
  have σ1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  obtain ⟨C0, l0⟩ := least_pos αβ tame few
  have mo := fun s hs => moment sV sE sN tame v0 few y stays rule (s := s) hs
  have g0 : 0 < v - C₂ * δ := by linarith
  have u0 : ∀ s ∈ Icc 0 T, 0 < -(σ * p s 0) := sign (fun s hs => (((y.pushed s hs 0).continuousAt.continuousWithinAt).const_smul σ).neg) (fun s hs h => by
    have h' : p s 0 = 0 := by rcases hσ with e | e <;> rw [e] at h <;> linarith
    have := (mo s hs).1
    rw [h'] at this
    linarith) way
  have au : ∀ s ∈ Icc 0 T, |p s 0| = -(σ * p s 0) := fun s hs => by rw [← abs_of_pos (u0 s hs), abs_neg, abs_mul, σ1, one_mul]
  have dw : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => σ * q s 0) (σ * -(N (q s) * p s 0)) s := fun s hs => ((friedmann sV sE sN y hs).1).const_mul σ
  have w : ∀ s ∈ Icc 0 T, σ * -(N (q s) * p s 0) = N (q s) * |p s 0| := fun s hs => by rw [au s hs]; ring
  have span : ∀ s ∈ Icc 0 T, σ * q s 0 - σ * q 0 0 ≤ β - α := fun s hs => by
    rcases hσ with e | e <;> rw [e] <;> linarith [(stays s hs).1, (stays s hs).2, (stays 0 h0).1, (stays 0 h0).2]
  have fast : ∀ s ∈ Icc 0 T, least N α v C₂ δ ≤ σ * -(N (q s) * p s 0) := fun s hs => by
    rw [w s hs, least]
    have a : N (fun _ => α) / C₂ ≤ N (q s) := by
      rw [div_le_iff₀ C0, mul_comm]
      exact tame.pace _ _ ⟨le_rfl, αβ⟩ (stays s hs)
    exact mul_le_mul a (Real.sqrt_le_iff.mpr ⟨abs_nonneg _, by rw [sq_abs]; exact (mo s hs).1⟩) (Real.sqrt_nonneg _) (tame.pos _ (stays s hs)).le
  refine ⟨fun x => ?_, ?_, fast s hs, ?_⟩
  · have a := slower (fun s hs => (rates sV sE sN y hs).1 x) dw (fun s hs => by
      rw [w s hs, abs_mul, abs_of_pos (tame.pos _ (stays s hs))]
      exact mul_le_mul_of_nonneg_left ((mo s hs).2.1 _) (tame.pos _ (stays s hs)).le) hs
    have b := abs_sub_abs_le_abs_sub (q s x.succ) (q 0 x.succ)
    linarith [b₀.2 x, span s hs]
  · obtain ⟨D, hD⟩ : ∃ D, D = C₁ / 2 * ((v + C₂ * δ) / (v - C₂ * δ)) := ⟨_, rfl⟩
    have D0 : 0 ≤ D := by
      have a := (abs_nonneg _).trans (mo 0 h0).2.2
      rw [← hD] at a
      have c : 0 < N (q 0) * p 0 0 ^ 2 := mul_pos (tame.pos _ (stays 0 h0)) (by linarith [(mo 0 h0).1])
      exact nonneg_of_mul_nonneg_left a c
    have a := slower (fun s hs => (((rates sV sE sN y hs).2.const_mul σ).neg).log (u0 s hs).ne') (fun s hs => (dw s hs).const_mul D) (fun s hs => by
      simp only [Pi.neg_apply]
      rw [abs_div, abs_neg, abs_mul, σ1, one_mul, abs_of_pos (u0 s hs), ← au s hs, div_le_iff₀ (by rw [au s hs]; exact u0 s hs), w s hs]
      refine (mo s hs).2.2.trans (le_of_eq ?_)
      rw [← hD, ← sq_abs]
      ring) hs
    have b : Real.log (-(σ * p s 0)) ≤ Real.log (-(σ * p 0 0)) + D * (β - α) := by
      have := mul_le_mul_of_nonneg_left (span s hs) D0
      have := (le_abs_self _).trans a
      simp only [Pi.neg_apply] at this
      linarith
    have c : |p s 0| ≤ |p 0 0| * Real.exp (D * (β - α)) := by
      rw [au s hs, au 0 h0, ← Real.exp_log (u0 s hs)]
      refine (Real.exp_le_exp.mpr b).trans (le_of_eq ?_)
      rw [Real.exp_add, Real.exp_log (u0 0 h0)]
    have d : |p 0 0| ≤ ρ := abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun i => p 0 i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)).trans mom) ρ0
    have e : |p s 0| ≤ most α β v C₁ C₂ ρ δ := by
      rw [most, ← hD]
      exact c.trans (mul_le_mul_of_nonneg_right d (Real.exp_nonneg _))
    exact (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans e)).mpr fun i => ((mo s hs).2.1 i).trans e
  · have a := slower (f := fun s => least N α v C₂ δ * s) (fun s _ => ((hasDerivAt_id s).const_mul _).congr_deriv (mul_one _)) dw (fun s hs => by rw [abs_of_pos l0]; exact fast s hs) hs
    have := (le_abs_self _).trans a
    simpa using this

/-- At a start of this kind the size does not stand still. -/
theorem moving {V N : (Fin (n + 1) → ℝ) → ℝ} {α β v C₁ C₂ r ρ δ : ℝ} (tame : Tame V N α β v C₁ C₂) (few : C₂ * δ < v) {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hz : z ∈ starts V α β r ρ δ) : z.2 0 ≠ 0 := fun h => by
  obtain ⟨b, -, rule⟩ := hz
  have N0 := tame.pos _ b.1
  have C1 : 1 ≤ C₂ := by
    by_contra c
    nlinarith [tame.pace _ _ b.1 b.1]
  have a := (le_abs_self _).trans rule
  have d : 0 ≤ δ := (abs_nonneg _).trans rule
  have e : 0 ≤ ∑ x : Fin n, z.2 x.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [h] at a
  nlinarith [tame.low _ b.1]

/-- The bound of the momenta is not less than the one at the start. -/
theorem most_ge {V N : (Fin (n + 1) → ℝ) → ℝ} {α β v C₁ C₂ r ρ δ : ℝ} (tame : Tame V N α β v C₁ C₂) (v0 : 0 < v) (few : C₂ * δ < v) (ρ0 : 0 ≤ ρ) {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hz : z ∈ starts V α β r ρ δ) : ρ ≤ most α β v C₁ C₂ ρ δ := by
  obtain ⟨b, -, rule⟩ := hz
  have αβ : α ≤ β := b.1.1.trans b.1.2
  have d : 0 ≤ C₂ * δ := mul_nonneg (least_pos αβ tame few).1.le ((abs_nonneg _).trans rule)
  have C0 : 0 ≤ C₁ := by
    by_contra h
    nlinarith [(abs_nonneg _).trans (tame.rate _ b.1), tame.low _ b.1]
  have g : 0 ≤ (v + C₂ * δ) / (v - C₂ * δ) := div_nonneg (by linarith) (by linarith)
  exact le_mul_of_one_le_right ρ0 (Real.one_le_exp (mul_nonneg (mul_nonneg (by linarith) g) (by linarith)))

/-- The direction of a start, as a sign. -/
theorem direction {a : ℝ} (h : a ≠ 0) : ∃ σ : ℝ, (σ = 1 ∧ a < 0 ∨ σ = -1 ∧ 0 < a) ∧ 0 < -(σ * a) := by
  rcases h.lt_or_gt with h | h
  · exact ⟨1, .inl ⟨rfl, h⟩, by linarith⟩
  · exact ⟨-1, .inr ⟨rfl, h⟩, by linarith⟩

/-- **(1) Bounds along a history.** Let the sizes of a history stay between `α` and `β`. Then each field changes at most by `β - α`, and the momenta stay at most `most`, a number that does not depend on the history or on its length. -/
theorem bounds {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {α β v C₁ C₂ r ρ δ : ℝ} (tame : Tame V N α β v C₁ C₂) (v0 : 0 < v) (few : C₂ * δ < v) (ρ0 : 0 ≤ ρ)
    {T : ℝ} {q p : ℝ → Fin (n + 1) → ℝ} (y : Motion (timed V E N) T q p) (stays : ∀ s ∈ Icc 0 T, q s 0 ∈ Icc α β) (start : (q 0, p 0) ∈ starts V α β r ρ δ) :
    ∀ s ∈ Icc 0 T, (∀ x : Fin n, |q s x.succ| ≤ r + (β - α)) ∧ ‖p s‖ ≤ most α β v C₁ C₂ ρ δ := fun s hs => by
  obtain ⟨σ, hσ, way⟩ := direction (moving tame few start)
  have h := along_history sV sE sN tame v0 few ρ0 y stays start (hσ.imp And.left And.left) way hs
  exact ⟨h.1, h.2.1⟩

/-- **(2) The least speed of the size.** As long as the size is between `α` and `β`, it changes at least with the speed `least`, a positive number. So a history whose sizes stay between `α` and `β` has at most the length `(β - α) / least`. -/
theorem short {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {α β v C₁ C₂ r ρ δ : ℝ} (tame : Tame V N α β v C₁ C₂) (v0 : 0 < v) (few : C₂ * δ < v) (ρ0 : 0 ≤ ρ)
    {T : ℝ} (T0 : 0 ≤ T) {q p : ℝ → Fin (n + 1) → ℝ} (y : Motion (timed V E N) T q p) (stays : ∀ s ∈ Icc 0 T, q s 0 ∈ Icc α β) (start : (q 0, p 0) ∈ starts V α β r ρ δ) :
    0 < least N α v C₂ δ ∧ (∀ s ∈ Icc 0 T, ∃ a, HasDerivAt (fun s => q s 0) a s ∧ least N α v C₂ δ ≤ |a|) ∧ T ≤ (β - α) / least N α v C₂ δ := by
  obtain ⟨σ, hσ, way⟩ := direction (moving tame few start)
  have hσ' : σ = 1 ∨ σ = -1 := hσ.imp And.left And.left
  have h := fun s hs => along_history sV sE sN tame v0 few ρ0 y stays start hσ' way (s := s) hs
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T0⟩
  have l0 := (least_pos ((stays 0 h0).1.trans (stays 0 h0).2) tame few).2
  refine ⟨l0, fun s hs => ⟨_, (friedmann sV sE sN y hs).1, ?_⟩, ?_⟩
  · refine ((h s hs).2.2.1.trans (le_abs_self _)).trans (le_of_eq ?_)
    rw [abs_mul]
    rcases hσ' with e | e <;> simp [e]
  · rw [le_div_iff₀ l0, mul_comm]
    refine (h T ⟨T0, le_rfl⟩).2.2.2.trans ?_
    have a := stays 0 h0
    have b := stays T ⟨T0, le_rfl⟩
    rcases hσ' with e | e <;> rw [e] <;> linarith [a.1, a.2, b.1, b.2]

/-- A function with a positive slope is larger right after. -/
theorem after {f : ℝ → ℝ} {a t : ℝ} (d : HasDerivAt f a t) (a0 : 0 < a) : ∀ᶠ s in 𝓝[>] t, f t < f s := by
  have h := ((hasDerivAt_iff_tendsto_slope.mp d).mono_left (nhdsWithin_mono t fun s (hs : t < s) => hs.ne')).eventually (lt_mem_nhds a0)
  filter_upwards [h, self_mem_nhdsWithin] with s h₁ h₂
  rw [slope_def_field] at h₁
  have c : 0 < s - t := sub_pos.mpr h₂
  have := (div_pos_iff_of_pos_right c).mp h₁
  linarith

/-- **The direction is kept.** As long as the size is between `α` and `β`, space shrinks (`0 < p 0`) at all moments if it shrinks at the start, and it grows (`p 0 < 0`) at all moments if it grows at the start. -/
theorem way_kept {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {α β v C₁ C₂ r ρ δ : ℝ} (tame : Tame V N α β v C₁ C₂) (v0 : 0 < v) (few : C₂ * δ < v) (ρ0 : 0 ≤ ρ)
    {T : ℝ} {q p : ℝ → Fin (n + 1) → ℝ} (y : Motion (timed V E N) T q p) (stays : ∀ s ∈ Icc 0 T, q s 0 ∈ Icc α β) (start : (q 0, p 0) ∈ starts V α β r ρ δ) {s : ℝ} (hs : s ∈ Icc 0 T) : (0 < p s 0 ↔ 0 < p 0 0) ∧ (p s 0 < 0 ↔ p 0 0 < 0) := by
  obtain ⟨σ, hσ, way⟩ := direction (moving tame few start)
  have h := (along_history sV sE sN tame v0 few ρ0 y stays start (hσ.imp And.left And.left) way hs).2.2.1
  have l0 := (least_pos ((stays s hs).1.trans (stays s hs).2) tame few).2
  have a : 0 < N (q s) * -(σ * p s 0) := by linarith
  have b := pos_of_mul_pos_right a (tame.pos _ (stays s hs)).le
  rcases hσ with ⟨e, c⟩ | ⟨e, c⟩ <;> simp only at c <;> rw [e] at b
  · exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => c, fun _ => by linarith⟩⟩
  · exact ⟨⟨fun _ => c, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩

/-- **The end is the last moment.** Let a history be at an end of the range of sizes at the moment `t` and move out of it there. Then no history with the same start stays between `α` and `β` for a longer time than `t`. -/
theorem last {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {α β : ℝ} (N0 : ∀ q, q 0 ∈ Icc α β → 0 < N q)
    {t : ℝ} (t0 : 0 ≤ t) {q p : ℝ → Fin (n + 1) → ℝ} (y : Motion (timed V E N) t q p) (out : q t 0 = α ∧ 0 < p t 0 ∨ q t 0 = β ∧ p t 0 < 0)
    {T' : ℝ} {q' p' : ℝ → Fin (n + 1) → ℝ} (y' : Motion (timed V E N) T' q' p') (q0 : q' 0 = q 0) (p0 : p' 0 = p 0) (stays : ∀ s ∈ Icc 0 T', q' s 0 ∈ Icc α β) : T' ≤ t := by
  by_contra c
  have lt : t < T' := not_le.mp c
  have tt : t ∈ Icc 0 T' := ⟨t0, lt.le⟩
  have o : (timed V E N).Smooth m := total_smooth fun _ => times_smooth (law_smooth sV sE) sN
  obtain ⟨e₁, e₂⟩ := motion_one o y ⟨fun s hs => y'.goes s ⟨hs.1, hs.2.trans lt.le⟩, fun s hs => y'.pushed s ⟨hs.1, hs.2.trans lt.le⟩⟩ q0.symm p0.symm t ⟨t0, le_rfl⟩
  rw [e₁, e₂] at out
  have pos := N0 _ (stays t tt)
  have d := (friedmann sV sE sN y' tt).1
  have near : ∀ᶠ s in 𝓝[>] t, s ∈ Icc 0 T' := Filter.mem_of_superset (Ioc_mem_nhdsGT lt) fun s hs => ⟨t0.trans hs.1.le, hs.2⟩
  rcases out with ⟨a, b⟩ | ⟨a, b⟩
  · obtain ⟨s, h₁, h₂⟩ := ((after d.neg (by rw [neg_neg]; exact mul_pos pos b)).and near).exists
    simp only [Pi.neg_apply] at h₁
    linarith [(stays s h₂).1]
  · obtain ⟨s, h₁, h₂⟩ := ((after d (neg_pos.mpr (mul_neg_of_pos_of_neg pos b))).and near).exists
    linarith [(stays s h₂).2]

/-- **(3) A history stops only at an end of the range of sizes.** From each start the history lasts for the time `T`, with sizes from `α` to `β` and with bounded fields and momenta. Or it comes before that, in the same bounds, to an end of the range and moves out of it there: it is at the smallest size `α` and space shrinks, or it is at the largest size `β` and space grows. (The speed of the size is `-N p 0`.) By `way_kept` the first is so if space shrinks at the start, and the second if it grows. By `last` the history cannot stay longer. -/
theorem ends {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {α β v C₁ C₂ r ρ δ : ℝ} (tame : Tame V N α β v C₁ C₂) (v0 : 0 < v) (few : C₂ * δ < v) (ρ0 : 0 ≤ ρ)
    {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hz : z ∈ starts V α β r ρ δ) {T : ℝ} (T0 : 0 ≤ T) :
    z ∈ Lasts (timed V E N) T (box α β (r + (β - α) + 1)) (most α β v C₁ C₂ ρ δ + 1) ∨
      ∃ t ∈ Icc 0 T, ∃ q p, Motion (timed V E N) t q p ∧ q 0 = z.1 ∧ p 0 = z.2 ∧ (∀ s ∈ Icc 0 t, q s ∈ box α β (r + (β - α) + 1) ∧ ‖p s‖ ≤ most α β v C₁ C₂ ρ δ + 1) ∧ (q t 0 = α ∧ 0 < p t 0 ∨ q t 0 = β ∧ p t 0 < 0) := by
  have αβ : α ≤ β := hz.1.1.1.trans hz.1.1.2
  have o : (timed V E N).Smooth m := total_smooth fun _ => times_smooth (law_smooth sV sE) sN
  obtain ⟨C0, l0⟩ := least_pos αβ tame few
  have big : ‖z.2‖ ≤ most α β v C₁ C₂ ρ δ + 1 := (push_le ρ0 hz.2.1).trans ((most_ge tame v0 few ρ0 hz).trans (le_add_of_nonneg_right zero_le_one))
  refine (goes_on o (box_compact α β _) (z := z) ⟨hz.1.1, fun x => (hz.1.2 x).trans (by linarith)⟩ big T0).imp id ?_
  rintro ⟨t, ht, q, p, y, q0, p0, inside, leaves⟩
  have start : (q 0, p 0) ∈ starts V α β r ρ δ := by rw [q0, p0]; exact hz
  have stays : ∀ s ∈ Icc 0 t, q s 0 ∈ Icc α β := fun s hs => (inside s hs).1.1
  have tt : t ∈ Icc 0 t := ⟨ht.1, le_rfl⟩
  have b := bounds sV sE sN tame v0 few ρ0 y stays start t tt
  have cq : ∀ i, ContinuousAt (fun s => q s i) t := fun i => (y.goes t tt i).continuousAt
  have cp : ContinuousAt p t := continuousAt_pi.mpr fun i => (y.pushed t tt i).continuousAt
  have e₁ : ∀ᶠ s in 𝓝[>] t, (∀ x : Fin n, |q s x.succ| ≤ r + (β - α) + 1) ∧ ‖p s‖ ≤ most α β v C₁ C₂ ρ δ + 1 := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds (Filter.Eventually.and (Filter.eventually_all.mpr fun x => ?_) ?_)
    · exact ((cq x.succ).abs.eventually (gt_mem_nhds (lt_of_le_of_lt (b.1 x) (lt_add_one _)))).mono fun _ h => h.le
    · exact (cp.norm.eventually (gt_mem_nhds (lt_of_le_of_lt b.2 (lt_add_one _)))).mono fun _ h => h.le
  refine ⟨t, ⟨ht.1, ht.2.le⟩, q, p, y, q0, p0, inside, ?_⟩
  obtain ⟨σ, hσ, way⟩ := direction (moving tame few hz)
  rw [← p0] at way
  have go := (along_history sV sE sN tame v0 few ρ0 y stays start (hσ.imp And.left And.left) way tt).2.2.1
  have up := after (((friedmann sV sE sN y tt).1).const_mul σ) (l0.trans_le go)
  have at_ := stays t tt
  have sg := way_kept sV sE sN tame v0 few ρ0 y stays start tt
  by_contra no
  refine leaves ?_
  rw [p0] at sg
  rcases hσ with ⟨e, sz⟩ | ⟨e, sz⟩
  · have lt : q t 0 < β := lt_of_le_of_ne at_.2 fun h => no (.inr ⟨h, sg.2.mpr sz⟩)
    filter_upwards [e₁, up, ((cq 0).eventually (gt_mem_nhds lt)).filter_mono nhdsWithin_le_nhds] with s h₁ h₂ h₃
    rw [e] at h₂
    exact ⟨⟨⟨by linarith [at_.1], h₃.le⟩, h₁.1⟩, h₁.2⟩
  · have lt : α < q t 0 := lt_of_le_of_ne at_.1 fun h => no (.inl ⟨h.symm, sg.1.mpr sz⟩)
    filter_upwards [e₁, up, ((cq 0).eventually (lt_mem_nhds lt)).filter_mono nhdsWithin_le_nhds] with s h₁ h₂ h₃
    rw [e] at h₂
    exact ⟨⟨⟨h₃.le, by linarith [at_.2]⟩, h₁.1⟩, h₁.2⟩

/-- **(4) Each history goes to an end of the range of sizes.** From each start there is a history that comes in a time of at most `(β - α) / least` to an end of the range of sizes and moves out of it there. Up to this moment the fields and the momenta stay bounded by numbers that are the same for all starts. -/
theorem reaches {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {α β v C₁ C₂ r ρ δ : ℝ} (tame : Tame V N α β v C₁ C₂) (v0 : 0 < v) (few : C₂ * δ < v) (ρ0 : 0 ≤ ρ)
    {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hz : z ∈ starts V α β r ρ δ) :
    ∃ t, 0 ≤ t ∧ t ≤ (β - α) / least N α v C₂ δ ∧ ∃ q p, Motion (timed V E N) t q p ∧ q 0 = z.1 ∧ p 0 = z.2 ∧ (∀ s ∈ Icc 0 t, q s ∈ box α β (r + (β - α) + 1) ∧ ‖p s‖ ≤ most α β v C₁ C₂ ρ δ + 1) ∧ (q t 0 = α ∧ 0 < p t 0 ∨ q t 0 = β ∧ p t 0 < 0) := by
  have αβ : α ≤ β := hz.1.1.1.trans hz.1.1.2
  have l0 := (least_pos αβ tame few).2
  have L0 : 0 ≤ (β - α) / least N α v C₂ δ := div_nonneg (by linarith) l0.le
  have time : ∀ {t : ℝ} {q p : ℝ → Fin (n + 1) → ℝ}, 0 ≤ t → Motion (timed V E N) t q p → q 0 = z.1 → p 0 = z.2 → (∀ s ∈ Icc 0 t, q s ∈ box α β (r + (β - α) + 1) ∧ ‖p s‖ ≤ most α β v C₁ C₂ ρ δ + 1) → t ≤ (β - α) / least N α v C₂ δ := fun t0 y q0 p0 h =>
    (short sV sE sN tame v0 few ρ0 t0 y (fun s hs => (h s hs).1.1) (by rw [q0, p0]; exact hz)).2.2
  rcases ends sV sE sN tame v0 few ρ0 hz (T := (β - α) / least N α v C₂ δ + 1) (by linarith) with ⟨q, p, y, q0, p0, h⟩ | ⟨t, ht, q, p, y, q0, p0, h, e⟩
  · linarith [time (by linarith) y q0 p0 h]
  · exact ⟨t, ht.1, time ht.1 y q0 p0 h, q, p, y, q0, p0, h, e⟩

/-! ### Part C. Relativity -/

/-- A slope along one direction gives the slope of the function. -/
theorem hill_line {F : (Fin (n + 1) → ℝ) → ℝ} {q : Fin (n + 1) → ℝ} (d : DifferentiableAt ℝ F q) {i : Fin (n + 1)} {a : ℝ} (h : HasDerivAt (fun t : ℝ => F (q + t • along i)) a 0) : hill F q i = a := by
  have l : HasDerivAt (fun t : ℝ => q + t • along i) (along i) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (along i)).const_add q
  have d' : HasFDerivAt F (fderiv ℝ F q) (q + (0 : ℝ) • along i) := by rw [zero_smul, add_zero]; exact d.hasFDerivAt
  exact (d'.comp_hasDerivAt (0 : ℝ) l).unique h

/-- The energy of the fields of relativity, with a positive energy `Λ` of empty space, and the lapse of a clock at rest satisfy all that is asked, for any range of sizes. -/
theorem relativity_tame (nb : Fin n → Finset (Fin n)) {Λ : ℝ} (Λ0 : 0 < Λ) (μ α β : ℝ) : Tame (energy nb Λ μ) proper α β (Real.exp (6 * α) * Λ) 6 (Real.exp (3 * (β - α))) where
  low q hq := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hq.1])) Λ0.le).trans (energy_low nb μ q)
  rate q _ := by
    obtain ⟨d, h, le⟩ := energy_rate nb Λ0.le μ q
    rwa [hill_line ((energy_smooth nb Λ μ (m := 1)).differentiable (by norm_num) q) h]
  pos q _ := Real.exp_pos _
  pace q q' h h' := by
    rw [proper, proper, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [h.1, h'.2])
  lapse q _ := by
    have h : HasDerivAt (fun t : ℝ => proper (q + t • along 0)) (Real.exp (-(3 * q 0)) * -3) 0 := by
      have l : HasDerivAt (fun t : ℝ => -(3 * (q 0 + t))) (-3) 0 := by simpa using (((hasDerivAt_id (0 : ℝ)).const_add (q 0)).const_mul 3).neg
      simpa [proper, along] using l.exp
    rw [hill_line ((proper_smooth (m := 1)).differentiable (by norm_num) q) h, abs_mul, abs_of_pos (Real.exp_pos _), proper]
    norm_num
    linarith [Real.exp_pos (-(3 * q 0))]

/-- The least speed of the size in relativity. -/
theorem relativity_least (Λ α β δ : ℝ) : least (proper (n := n)) α (Real.exp (6 * α) * Λ) (Real.exp (3 * (β - α))) δ = Real.exp (-(3 * β)) * √(Real.exp (6 * α) * Λ - Real.exp (3 * (β - α)) * δ) := by
  rw [least, proper, ← Real.exp_sub]
  congr 2
  ring

/-- **Relativity: one size and interacting fields on a lattice.** Let the energy `Λ` of empty space be positive, and let Hamilton's rule be true at the start up to `δ`, with `exp (3 (β - α)) δ < exp (6 α) Λ`. The time is the one of a clock at rest. Then the history from this start comes to an end of the range of sizes and moves out of it there: at `α` while space shrinks, or at `β` while space grows. It needs at most the time that is given here, and up to then the fields and the momenta stay bounded by numbers that are the same for all starts. -/
theorem relativity_reaches (nb : Fin n → Finset (Fin n)) {Λ : ℝ} (Λ0 : 0 < Λ) (μ : ℝ) {h : ℝ → W →L[ℂ] W} (sh : ContDiff ℝ 1 h) {α β r ρ δ : ℝ} (ρ0 : 0 ≤ ρ) (few : Real.exp (3 * (β - α)) * δ < Real.exp (6 * α) * Λ)
    {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hz : z ∈ starts (energy nb Λ μ) α β r ρ δ) :
    ∃ t, 0 ≤ t ∧ t ≤ (β - α) / (Real.exp (-(3 * β)) * √(Real.exp (6 * α) * Λ - Real.exp (3 * (β - α)) * δ)) ∧ ∃ q p, Motion (timed (energy nb Λ μ) (content h) proper) t q p ∧ q 0 = z.1 ∧ p 0 = z.2 ∧
      (∀ s ∈ Icc 0 t, q s ∈ box α β (r + (β - α) + 1) ∧ ‖p s‖ ≤ most α β (Real.exp (6 * α) * Λ) 6 (Real.exp (3 * (β - α))) ρ δ + 1) ∧ (q t 0 = α ∧ 0 < p t 0 ∨ q t 0 = β ∧ p t 0 < 0) := by
  rw [← relativity_least (n := n)]
  exact reaches (m := 0) (energy_smooth nb Λ μ) (content_smooth sh) proper_smooth (relativity_tame nb Λ0 μ α β) (by positivity) few ρ0 hz

#print axioms goes_on
#print axioms slower
#print axioms starts_near
#print axioms least_pos
#print axioms rates
#print axioms moment
#print axioms sign
#print axioms along_history
#print axioms moving
#print axioms most_ge
#print axioms direction
#print axioms bounds
#print axioms short
#print axioms after
#print axioms way_kept
#print axioms last
#print axioms ends
#print axioms reaches
#print axioms hill_line
#print axioms relativity_tame
#print axioms relativity_least
#print axioms relativity_reaches
end Fieldhistories
