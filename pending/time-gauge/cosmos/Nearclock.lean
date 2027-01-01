import Thinslab
import Fastnear
import Clockbothways
import Longclock

/- **A clock near the size at which it is set: the least time of the histories is chosen before the clock.**

`Clockbothways.clock_both` is about a clock that is set at the size `a₀` of space. In nearly all of what the state says within `d` of this size, it shows the time before and after along whole histories. There the histories last at least a time `t₀ > 0`, but `t₀` was chosen after the clock and after `d`. So it was not shown that the clock makes one step within a history.

**What is proved.** `near_both` and `clock_both` are the theorems of `Clockbothways` with this order of the choices: the start at the size `a₀`, then the window `R` and the part `c₀`, then `δ` and `ε`, then the time `t₀ > 0`, then the clock (`m`, `ω`) and the energy `g` of the rest, then `ζ`, then `d₀` and the thickness `d` of the slab, then the step `τ`, the packets, `η`, and the least `K`. So `t₀` depends neither on the clock nor on `d`.
Four things are used. The bounds of the state in a thin slab do not depend on the other matter (`Thinslab.slab`). The two numbers about packets are right for clocks with any number of levels (`Longclock.missed_both`, `fast_both`). Starts near `a₀` with large momenta have little weight however thin the slab is (`Fastnear.fast_near`). And for starts whose momenta are at most `ρ` all other errors get small for large `K`, so the least time depends on `ρ` only (`slow_way`, `lasting`).

**What this does not show.** `d₀` is chosen after the clock. There is a reason not to expect the other order: a start within `d` of `a₀` lies at a moment up to `d` divided by the speed of the size away from the moment with the size `a₀`, and a clock that is fine enough tells these moments apart. It is then not set to zero at such a start. `Clockticks.not_twice` proves this last step for one history. That the theorem with the other order is false is not proved here. So for a finer clock the slab has to be thinner. The part `c₀` is a part of what the state says in this slab. How large `K` has to be depends on the clock and on `d`. All other limits of `Clockbothways` stay: the clock is ideal and is set by hand, and there is one size and finitely many fields. -/
namespace Nearclock
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Anypart Manystarts Manytones Familypackets Mostof Mostgood Mostgravity Everyfield Wholeway Fieldlocal Fieldhistories Likeours Fieldexists Anystart Clockbeside Clockinside Nearsize Nearstarts Clockset Backwards Clockbothways
open Fieldway hiding follow
open Allthrough hiding all_way every_state
open Anydirection (some_window)
open Fieldbalance (full)
open Fieldenergy (join)

universe u w
variable {n : ℕ}

/-! ### The starts whose momenta are bounded -/

/-- **How long the histories last at least** that start with sizes between `α₂` and `β₂` and with momenta of at most `ρ`, until the size leaves the range from `α₁` to `β₁`. It depends on the lapse `N`, the potential and `δ`, and not on the other matter. -/
noncomputable def lasting (N : (Fin (n + 1) → ℝ) → ℝ) (α₁ α₂ β₂ β₁ v C₁ C₂ ρ δ : ℝ) : ℝ := min (α₂ - α₁) (β₁ - β₂) / (C₂ * N (fun _ => α₁) * (most α₁ β₁ v C₁ C₂ ρ δ + 1))

theorem lasting_pos {V N : (Fin (n + 1) → ℝ) → ℝ} {α₁ α₂ β₂ β₁ v C₁ C₂ ρ δ : ℝ} (a₂ : α₁ < α₂) (w : α₂ ≤ β₂) (b₂ : β₂ < β₁) (tame : Tame V N α₁ β₁ v C₁ C₂) (few : C₂ * δ < v) (ρ0 : 0 < ρ) : 0 < lasting N α₁ α₂ β₂ β₁ v C₁ C₂ ρ δ := by
  have αβ : α₁ ≤ β₁ := by linarith
  have C0 := (least_pos αβ tame few).1
  have n0 : 0 < N fun _ => α₁ := tame.pos _ ⟨le_rfl, αβ⟩
  have : 0 ≤ most α₁ β₁ v C₁ C₂ ρ δ := mul_nonneg ρ0.le (Real.exp_pos _).le
  exact div_pos (lt_min (by linarith) (by linarith)) (by positivity)

/-- **Starts with bounded momenta that do not tell time all the way have little weight**, in the direction `κ`, with `κ = 1` or `κ = -1`. The bound `ρ` for the momenta is any positive number, and the least time `lasting` of the histories depends on it and not on the other matter or on `ε`. Only the packets and the least `K` depend on them. `near` is the estimate of the state by `Fieldwide.wide`. -/
theorem slow_way {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (many : 3 * (n + 1) ≤ 2 * m) (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) (self : ∀ q u v, ⟪E q u, v⟫_ℂ = ⟪u, E q v⟫_ℂ)
    {α α₁ α₂ α₃ β₃ β₂ β₁ β r r₂ L v C₁ C₂ : ℝ} (a₂ : α₁ < α₂) (a₃ : α₂ < α₃) (b₃ : β₃ < β₂) (b₂ : β₂ < β₁) (w : α₃ ≤ β₃) (tame : Tame V N α₁ β₁ v C₁ C₂) (v0 : 0 < v) (L0 : 0 ≤ L) {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j)
    {κ : ℝ} (sign : κ = 1 ∨ κ = -1) {R : ℝ} (R0 : 0 < R) (hR : Metric.cthickening R (box α₁ β₁ (r + 1 + (β₁ - α₁) + 1) : Set (Fin (n + 1) → ℝ)) ⊆ room α β r₂)
    {δ ρ ε : ℝ} (δ0 : 0 < δ) (few : C₂ * δ < v) (ρ0 : 0 < ρ) (ε0 : 0 < ε) {τ : ℝ} (τ0 : 0 < τ) :
    ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ →
      ∫ q in box α β r₂, (‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) ≤ L * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2 → ∀ a₀ b₀ : Fin (n + 1) → ℝ,
      ∀ S : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ S, spot K a₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ∑ i, push K R b₀ x.2 i ^ 2 ≤ ρ ^ 2 ∧ ¬Through κ V E N α β α₁ β₁ (lasting N α₁ α₂ β₂ β₁ v C₁ C₂ ρ δ) (box α₂ β₂ (r + 1)) M₀ δ τ R η q p M c A K Ψ (start K R a₀ b₀ x)) → ∑ x ∈ S, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∫ q in box α β r₂, ‖Ψ q‖ ^ 2 := by
  have αβ : α₁ ≤ β₁ := by linarith
  obtain ⟨C0, l0⟩ := least_pos αβ tame few
  obtain ⟨b, hb⟩ : ∃ b, b = most α₁ β₁ v C₁ C₂ ρ δ + 1 := ⟨_, rfl⟩
  have b0 : 0 < b := by
    have : 0 ≤ most α₁ β₁ v C₁ C₂ ρ δ := mul_nonneg ρ0.le (Real.exp_pos _).le
    linarith
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = lasting N α₁ α₂ β₂ β₁ v C₁ C₂ ρ δ := ⟨_, rfl⟩
  rw [← ht₀]
  rw [lasting, ← hb] at ht₀
  obtain ⟨J, hJ⟩ := exists_nat_gt ((β₁ - α₁) / least N α₁ v C₂ δ / τ)
  rw [div_lt_iff₀ τ0] at hJ
  obtain ⟨r', hr'⟩ : ∃ r', r' = r + 1 + (β₁ - α₁) + 1 := ⟨_, rfl⟩
  rw [← hr'] at hR
  have sub : (box α₂ β₂ (r + 1) : Set (Fin (n + 1) → ℝ)) ⊆ box α₁ β₁ r' := fun q hq => ⟨⟨a₂.le.trans hq.1.1, hq.1.2.trans b₂.le⟩, fun x => (hq.2 x).trans (by linarith)⟩
  have near' : Metric.cthickening R (box α₂ β₂ (r + 1) : Set (Fin (n + 1) → ℝ)) ⊆ Metric.cthickening R (box α₁ β₁ r') := Metric.cthickening_subset_of_subset R sub
  have cB : IsCompact (Metric.cthickening R (box α₁ β₁ r' : Set (Fin (n + 1) → ℝ))) := (box_compact α₁ β₁ r').cthickening
  obtain ⟨q, p, M, c, A, fam, h⟩ := Longway.slow_steps (X := Unit) (C := fun _ : Unit => law V E) (N := fun _ => way κ N) (room_open α β r₂) (by simpa using many) (fun _ => weak_smooth (room_open α β r₂) (law_fine sV sE _)) (fun _ q _ u v => self q u v) (fun _ => (way_smooth κ sN).contDiffOn) (box_compact α₂ β₂ (r + 1)) (box_compact α₁ β₁ r') sub ((Metric.self_subset_cthickening _).trans hR) R0 hR even₀ wide (√L) δ0 ε0 ρ0 J (T := fun j => j * τ) (b := max ρ b) (by simp) (fun j => by positivity) (le_max_left _ _)
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h η η0
  refine ⟨K₀, K1, fun K hK Ψ Ψ₁ Ψ₂ so near a₀ b₀ S hS => ?_⟩
  have cΨ : Continuous Ψ := continuousOn_univ.mp so.cont
  have cΨ₁ : ∀ i, Continuous (Ψ₁ i) := fun i => continuousOn_univ.mp (so.cont₁ i)
  obtain ⟨hP, -⟩ := both_conditions a₃ b₃ L0 (hR.trans (room_box α β r₂)) near' cΨ cΨ₁ near
  have ob : Obeys (law V E) K (Metric.cthickening R (box α₁ β₁ r')) Ψ := strong_weak isOpen_univ cB (subset_univ _) (law_fine (m := m) sV sE univ).fit so
  have is : ∀ z, Followed (fun _ : Unit => law V E) (fun _ => way κ N) (box α₂ β₂ (r + 1)) (box α₁ β₁ r') ρ δ (max ρ b) η J (fun j => j * τ) q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) z → Through κ V E N α β α₁ β₁ t₀ (box α₂ β₂ (r + 1)) M₀ δ τ R η q p M c A K Ψ z := fun z ⟨near, j, hj, lasts, follows, top⟩ => by
    obtain ⟨mo, go, tu⟩ := (fam j).1 z ⟨near, lasts⟩
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := (fam j).2 z ⟨near, lasts⟩
    simp only [Fintype.sum_unique] at follows
    have tells : Tells V E (way κ N) α β (box α₂ β₂ (r + 1)) M₀ δ (j * τ) R η (q j) (p j) (M j) (c j) (A j) K Ψ z := ⟨near.1, by rw [← law_ham V E]; exact near.2.2 (), mo, ⟨e₁, e₂⟩, tu.trans (hR.trans fun _ h => h.1), go, ⟨e₃, e₄, e₅⟩, follows⟩
    obtain ⟨t, t0, t1, q', p', y, q0, p0, stays, leaves⟩ := reaches sV sE sN tame v0 few ρ0.le (z := (z.1, κ • z.2)) (turn_starts sign ⟨⟨⟨a₂.le.trans tells.place.1.1, tells.place.1.2.trans b₂.le⟩, tells.place.2⟩, near.2.1, tells.rule⟩)
    obtain ⟨q₂, p₂, y₂, q₂0, p₂0, stays₂⟩ := lasts
    have le : j * τ ≤ t := last sV sE sN tame.pos t0 y leaves (motion_back sign y₂) (by rw [q₂0, q0]) (by rw [p₂0, p0]) fun s hs => (stays₂ s hs).1.1
    have jJ : j < J := by
      refine lt_of_le_of_ne hj fun e => ?_
      rw [e] at le
      linarith
    have lt : t < (j + 1) * τ := by
      by_contra no
      push_neg at no
      refine top jJ ⟨q', fun s => κ • p' s, motion_turn sign ⟨fun s hs => y.goes s ⟨hs.1, hs.2.trans ?_⟩, fun s hs => y.pushed s ⟨hs.1, hs.2.trans ?_⟩⟩, q0, by show κ • p' 0 = z.2; rw [p0]; exact twice_turn sign _, fun s hs => ?_⟩
      · push_cast; exact no
      · push_cast; exact no
      · obtain ⟨a, a'⟩ := stays s ⟨hs.1, hs.2.trans (by push_cast; exact no)⟩
        rw [norm_turn sign, hr']
        exact ⟨a, a'.trans (by rw [← hb]; exact le_max_right _ _)⟩
    have o : (timed V E N).Smooth m := total_smooth fun _ => times_smooth (law_smooth sV sE) sN
    refine ⟨t, q', p', y, q0, p0, fun s hs => (stays s hs).1.1, leaves, ht₀.le.trans (long sV sE sN tame C0 b0 t0 y (fun s hs => ⟨(stays s hs).1.1, (stays s hs).2.trans hb.ge⟩) q0 leaves tells.place.1), j, le, lt, tells, fun s hs => ?_⟩
    exact (motion_one o (motion_back sign tells.history) ⟨fun s hs => y.goes s ⟨hs.1, hs.2.trans le⟩, fun s hs => y.pushed s ⟨hs.1, hs.2.trans le⟩⟩ (by rw [tells.start.1, q0]) (by show κ • p j z 0 = p' 0; rw [tells.start.2, p0]) s hs).1
  have s := h K hK Ψ Ψ₁ cΨ.continuousOn (fun i => (cΨ₁ i).continuousOn) (fun i q _ => so.slope i q (mem_univ q)) (fun _ => ob) hP a₀ b₀ S fun x hx => ⟨(hS x hx).1, (hS x hx).2.1, fun f => (hS x hx).2.2 (is _ f)⟩
  exact s.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set ((cΨ.norm.pow 2).continuousOn.integrableOn_compact (box_compact α β r₂)) (.of_forall fun _ => sq_nonneg _) (hR.trans (room_box α β r₂)).eventuallyLE) ε0.le)

/-- **Finitely many starts near `a₀` carry a fixed part of the thin slab**, with the number `c` of `Longway.Missed`. -/
theorem some_near {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} {R c K₁ : ℝ} (all : Longway.Missed W M₀ R c K₁) {a₀ d r K : ℝ} (d0 : 0 < d) (d1 : d ≤ 1) (K0 : 0 < K) (k₁ : K₁ ≤ K) (k₂ : (n + 1) / (d / 2) ^ 2 ≤ K) {Ψ : (Fin (n + 1) → ℝ) → W} (cΨ : Continuous Ψ) (s₀ b₀ : Fin (n + 1) → ℝ) :
    ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1)) ∧ c / 2 * ∫ q in box (a₀ - d / 2) (a₀ + d / 2) r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ b₀ x) := by
  classical
  have inside := spots_inside (α₂ := a₀ - d / 2) (β₂ := a₀ + d / 2) (α₁ := a₀ - d) (β₁ := a₀ + d) (r := r) (by positivity : 0 < d / 2) (by linarith) (by linarith) (by linarith) K0 k₂
  have finite := Manytones.places_few (box_compact (n := n) (a₀ - d) (a₀ + d) (r + 1)).isBounded K0 s₀
  obtain ⟨sm, low⟩ := all K k₁ Ψ cΨ s₀ b₀ _ (box_compact (a₀ - d / 2) (a₀ + d / 2) r) finite.toFinset fun m ⟨q, hq, hm⟩ => finite.mem_toFinset.mpr (inside q hq _ hm)
  have pick : ∀ m : Fin (n + 1) → ℤ, ∃ N : Finset (Fin (n + 1) → ℤ), (∑' k, ‖begun K R M₀ Ψ (spot K s₀ m) (push K R b₀ k) []‖ ^ 2) / 2 ≤ ∑ k ∈ N, ‖begun K R M₀ Ψ (spot K s₀ m) (push K R b₀ k) []‖ ^ 2 := fun m => by
    have t0 : 0 ≤ ∑' k, ‖begun K R M₀ Ψ (spot K s₀ m) (push K R b₀ k) []‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    rcases t0.eq_or_lt with z | p
    · exact ⟨∅, by rw [← z]; simp⟩
    · obtain ⟨N, hN⟩ := ((sm m).hasSum.eventually (lt_mem_nhds (half_lt_self p))).exists
      exact ⟨N, hN.le⟩
  choose N hN using pick
  refine ⟨finite.toFinset ×ˢ finite.toFinset.biUnion N, fun x hx => finite.mem_toFinset.mp (Finset.mem_product.mp hx).1, ?_⟩
  rw [Finset.sum_product]
  have : ∀ m ∈ finite.toFinset, (∑' k, ‖begun K R M₀ Ψ (spot K s₀ m) (push K R b₀ k) []‖ ^ 2) / 2 ≤ ∑ k ∈ finite.toFinset.biUnion N, heft K R M₀ Ψ (start K R s₀ b₀ (m, k)) := fun m hm =>
    (hN m).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_biUnion_of_mem N hm) fun _ _ _ => sq_nonneg _)
  refine le_trans ?_ (Finset.sum_le_sum this)
  rw [← Finset.sum_div]
  linarith

/-- **What a question that sees nothing at the size `a₀` sees in the answers at the starts near this size.** The number `C` depends on the energy of the other matter. -/
theorem unseen_near {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (W' : Type*) [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [CompleteSpace W] [CompleteSpace W'] {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {α β v D r r₂ U R : ℝ} (T : Fieldflow.Tame α β v D V E) (D0 : 0 ≤ D) (r0 : 0 ≤ r₂) (U0 : 0 ≤ U) {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (pos : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (R0 : 0 < R) :
    ∃ C, 0 < C ∧ ∀ d, 0 < d → 3 * d ≤ 1 → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → ∀ a₀ : ℝ, α ≤ a₀ - 3 * d → a₀ + 3 * d ≤ β → ∀ e, 0 ≤ e → (∀ c ∈ Icc α β, ∫ f in disc n (√n * r₂ + 3), ‖Ψ (join c f)‖ ^ 2 ≤ U * e) → ∫ q in box α β r₂, ‖Ψ q‖ ^ 2 ≤ U * e →
      ∀ Z : W →L[ℂ] W', (∀ f, Z (Ψ (join a₀ f)) = 0 ∧ Z (Ψ₁ 0 (join a₀ f)) = 0) → ∀ (s₀ b₀ : Fin (n + 1) → ℝ) (F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ))), (∀ x ∈ F, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) ∧ {q | far (q - spot K s₀ x.1) ≤ R ^ 2} ⊆ box α β r₂) →
        ∑ x ∈ F, ‖Z (begun K R M₀ Ψ (spot K s₀ x.1) (push K R b₀ x.2) [])‖ ^ 2 ≤ ‖Z‖ ^ 2 * (C * (d ^ 3 * e)) := by
  obtain ⟨A, K₁, A0, K11, unseen⟩ := Thinslab.unseen (W' := W') T D0 r0
  obtain ⟨C, C0, near⟩ := near_box (W := W') pos R0
  refine ⟨C * (27 * (A * U) + U) + 1, by positivity, fun d d0 d1 => ⟨max K₁ (1 / d ^ 5), K11.trans (le_max_left _ _), fun K hK Ψ Ψ₁ Ψ₂ so a₀ hα hβ e e0 big whole Z zero s₀ b₀ F hF => ?_⟩⟩
  have k₁ := (le_max_left _ _).trans hK
  have k₂ := (le_max_right _ _).trans hK
  have cΨ : Continuous Ψ := continuousOn_univ.mp so.cont
  have few := unseen K k₁ Ψ Ψ₁ Ψ₂ so a₀ (3 * d) (by positivity) d1 hα hβ (U * e) big Z zero
  have s := near K (K11.trans k₁) (fun q => Z (Ψ q)) (Z.continuous.comp cΨ) a₀ d d0 k₂ s₀ b₀ α β (r + 1) r₂ _ _ (asked_less cΨ (box_compact α β r₂) whole) few F hF
  simp only [← begun_ask R0 K M₀ cΨ Z] at s
  refine s.trans ?_
  have t : 0 ≤ ‖Z‖ ^ 2 * (d ^ 3 * e) := by positivity
  linarith

/-- Each of finitely many is fast, or bad in the first way, or in the second, or only in the third. So the sum is at most the sum of the four bounds. -/
theorem four_kinds {X : Type*} {w : X → ℝ} (slow P Q : X → Prop) (F : Finset X) {a : ℝ} (zero : ∀ S ⊆ F, (∀ x ∈ S, ¬slow x) → ∑ x ∈ S, w x ≤ a / 4) (one : ∀ S ⊆ F, (∀ x ∈ S, slow x ∧ ¬P x) → ∑ x ∈ S, w x ≤ a / 4) (two : ∀ S ⊆ F, (∀ x ∈ S, slow x ∧ ¬Q x) → ∑ x ∈ S, w x ≤ a / 4) (three : ∀ S ⊆ F, (∀ x ∈ S, P x ∧ Q x) → ∑ x ∈ S, w x ≤ a / 4) : ∑ x ∈ F, w x ≤ a := by
  classical
  have h := zero (F.filter fun x => ¬slow x) (Finset.filter_subset _ _) fun x hx => (Finset.mem_filter.mp hx).2
  have sl : ∀ S ⊆ F.filter slow, S ⊆ F ∧ ∀ x ∈ S, slow x := fun S hS => ⟨hS.trans (Finset.filter_subset _ _), fun x hx => (Finset.mem_filter.mp (hS hx)).2⟩
  have k := three_kinds P Q (F.filter slow) (fun S hS b => one S (sl S hS).1 fun x hx => ⟨(sl S hS).2 x hx, b x hx⟩) (fun S hS b => two S (sl S hS).1 fun x hx => ⟨(sl S hS).2 x hx, b x hx⟩) fun S hS b => three S (sl S hS).1 b
  rw [← Finset.sum_filter_add_sum_filter_not F slow]
  linarith

/-- For large `K` the error in `Fastnear.fast_near` is small beside what the slab holds. -/
theorem small_edge {C₂ U s d K e : ℝ} (s0 : 0 < s) (d0 : 0 < d) (K0 : 0 < K) (e0 : 0 ≤ e) (hK : 8 * C₂ * U / (s * d ^ 3) ≤ K) : C₂ / (d ^ 2 * K) * (U * e) ≤ s / 8 * (d * e) := by
  rw [div_le_iff₀ (by positivity)] at hK
  have := mul_le_mul_of_nonneg_right hK e0
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- A small part of the whole state is a part of what the slab holds. -/
theorem small_part {U s d e : ℝ} (s0 : 0 < s) (U0 : 0 ≤ U) (de : 0 ≤ d * e) : s * d / (4 * (U + 1)) * (U * e) ≤ s * (d * e) / 4 := by
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_nonneg s0.le de]

/-- From the lower bound for the good starts and the upper bound for the slab. -/
theorem part_of {U c ε x y z : ℝ} (U0 : 0 ≤ U) (c0 : 0 < c) (ε0 : 0 < ε) (x0 : 0 ≤ x) (up : y ≤ U * x) (low : c * x / (1 + ε) ≤ z) : c / (U + 1) / (1 + ε) * y ≤ z := by
  refine le_trans ?_ low
  refine (mul_le_mul_of_nonneg_left (up.trans (by linarith : U * x ≤ (U + 1) * x)) (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- The good starts of finitely many starts near `a₀` carry a part of the slab. -/
theorem part_near {c₁ L d e x y : ℝ} (L0 : 0 < L) (c0 : 0 < c₁) (most : d / 2 * e ≤ L * x) (sum : c₁ / 2 * x ≤ y) : c₁ / (4 * L) * (d * e) ≤ y := by
  refine le_trans ?_ sum
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left ((div_le_iff₀' L0).mpr most) (by positivity : 0 ≤ c₁ / 2))
  field_simp
  ring

/-- **Starts near `a₀` with momenta above `ρ` have little weight**, in the numbers of the slab. -/
theorem quick_near {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {C' C₂ ρ s U d e K a₀ α β r₂ : ℝ} (C0 : 0 ≤ C') (C₂0 : 0 ≤ C₂) (ρ0 : 0 < ρ) (s0 : 0 < s) (d0 : 0 < d) (K0 : 0 < K) (e0 : 0 ≤ e) (hρ : 12 * C' * U / ρ ^ 2 ≤ s / 8) (hK : 8 * C₂ * U / (s * d ^ 3) ≤ K) {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W}
    (twice : ∫ q in box (a₀ - 2 * d) (a₀ + 2 * d) r₂, full K⁻¹ Ψ Ψ₁ q ≤ U * (2 * d * e)) (whole : ∫ q in box α β r₂, ‖Ψ q‖ ^ 2 ≤ U * e) {x : ℝ}
    (f : x ≤ 6 * C' / ρ ^ 2 * (∫ q in box (a₀ - 2 * d) (a₀ + 2 * d) r₂, full K⁻¹ Ψ Ψ₁ q) + C₂ / (d ^ 2 * K) * ∫ q in box α β r₂, ‖Ψ q‖ ^ 2) : x ≤ s * (d * e) / 4 := by
  have f₁ : 6 * C' / ρ ^ 2 * (U * (2 * d * e)) ≤ s / 8 * (d * e) := (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hρ (by positivity))
  have g₁ := mul_le_mul_of_nonneg_left twice (by positivity : 0 ≤ 6 * C' / ρ ^ 2)
  have g₂ := mul_le_mul_of_nonneg_left whole (by positivity : 0 ≤ C₂ / (d ^ 2 * K))
  linarith [small_edge (C₂ := C₂) (U := U) s0 d0 K0 e0 hK]

/-- The number `ρ` that bounds the momenta of the good starts. -/
theorem some_bound {X s : ℝ} (X0 : 0 ≤ X) (s0 : 0 < s) : ∃ ρ, 0 < ρ ∧ X / ρ ^ 2 ≤ s := by
  refine ⟨√(X / s + 1), by positivity, ?_⟩
  rw [Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
  have : s * (X / s + 1) = X + s := by field_simp
  linarith

/-- **Near the size `a₀` nearly all of the state comes from starts that are good in both directions, and the least time of their histories is chosen before the other matter and before `d`.** This is `Clockbothways.near_both` with the order of the choices changed. The window `R` is chosen first. `c₁` and `C'` are the numbers about packets (`Longway.Missed`, `Longway.Fast`). Then come the part `c₀`, `δ` and `ε`, and the time `t₀`. Only then come the space `W` of the other matter, its energy `h`, the error `ζ` and the thickness `d` of the slab. -/
theorem near_both {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) V)
    {α α₁ α₂ β₂ β₁ β v C₁ a₀ R₀ R₁ r : ℝ} (v0 : 0 < v) (low : ∀ q, q 0 ∈ Icc α β → v ≤ V q) (rate : ∀ q, q 0 ∈ Icc α β → |hill V q 0| ≤ C₁ * V q) (P Θ : ℝ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (h₀ : a₀ ∈ Ioo α₂ β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hR : R₀ + 2 * (β - α) + 3 + √n * (R₀ + 2 * (β - α) + 7) ≤ R₁)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R, 0 < R ∧ ∀ c₁ C' : ℝ, 0 < c₁ → 0 ≤ C' → ∃ c₀, 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < v → 0 < ε → ∃ t₀, 0 < t₀ ∧
      ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (K₁ : ℝ), Longway.Missed W M₀ R c₁ K₁ → Longway.Fast W M₀ R C' → ∀ (W' : Type w) [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [CompleteSpace W'],
      ∀ (h : ℝ → W →L[ℂ] W), ContDiff ℝ (2 * (n + 1) + 1 : ℕ) h → (∀ a u v, ⟪h a u, v⟫_ℂ = ⟪u, h a v⟫_ℂ) → ∀ ζ : ℝ, 0 < ζ → ∃ d₀, 0 < d₀ ∧ ∀ d, 0 < d → d ≤ d₀ → ∀ τ, 0 < τ → ∃ q p M c A q' p' M' c' A', ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂,
      Solves univ K metric 0 0 0 0 V (content h) Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ →
      (0 < amount K a₀ R₀ Ψ Ψ₁ → 0 < ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2) ∧
      ∀ Z : W →L[ℂ] W', (∀ f, Z (Ψ (join a₀ f)) = 0 ∧ Z (Ψ₁ 0 (join a₀ f)) = 0) → ∀ s₀ k₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) ∧ Bothways V h α₁ β₁ t₀ M₀ δ τ R η q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) ∧ ‖Z (begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) [])‖ ≤ ζ * ‖Z‖ * ‖begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) []‖) ∧
        c₀ / (1 + ε) * ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) ∧ ¬(Bothways V h α₁ β₁ t₀ M₀ δ τ R η q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) ∧ ‖Z (begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) [])‖ ≤ ζ * ‖Z‖ * ‖begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) []‖)) →
          ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  have h₁ : a₀ ∈ Ioo α β := ⟨by linarith [h₀.1], by linarith [h₀.2]⟩
  have h₁' := Ioo_subset_Icc_self h₁
  have D0 : 0 < β - α := by linarith [h₁.1, h₁.2]
  have n0 := Real.sqrt_nonneg n
  have sub : ∀ q : Fin (n + 1) → ℝ, q 0 ∈ Icc α₁ β₁ → q 0 ∈ Icc α β := fun q hq => ⟨a₁.le.trans hq.1, hq.2.trans b₁.le⟩
  have tame := rest_tame (α₁ := α₁) (β₁ := β₁) v0 (fun q hq => low q (sub q hq)) fun q hq => rate q (sub q hq)
  have rate' : ∀ q : Fin (n + 1) → ℝ, q 0 ∈ Icc α β → |fderiv ℝ V q (along 0)| ≤ max C₁ 0 * V q := fun q hq => (rate q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (v0.le.trans (low q hq)))
  obtain ⟨r₂, hr₂⟩ : ∃ r₂, r₂ = R₀ + 2 * (β - α) + 4 := ⟨_, rfl⟩
  have rr : r ≤ r₂ := by rw [hr, hr₂]; linarith
  have r20 : 0 ≤ r₂ := by rw [hr₂]; positivity
  obtain ⟨R, R0', hR'⟩ := some_window (n := n) (r' := r + 1 + (β₁ - α₁) + 1) (r₂ := r₂) a₁ b₁ (by rw [hr, hr₂]; linarith)
  have inside : (Metric.cthickening R (box α₂ β₂ (r + 1)) : Set (Fin (n + 1) → ℝ)) ⊆ box α β r₂ :=
    (Metric.cthickening_subset_of_subset R (box_less a₂.le b₂.le (by linarith [h₀.1, h₀.2]))).trans (hR'.trans (room_box _ _ _))
  obtain ⟨L, U, L0, U0, slab⟩ := Thinslab.slab.{u} (R₁ := R₁) (r₂ := r₂) P Θ (sV.of_le (by norm_cast; omega)) v0 (le_max_right C₁ 0) rate' h₁ R0 hr rr (by rw [hr₂]; convert hR using 3; ring)
  refine ⟨R, R0', fun c₁ C' c0 C0' => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = c₁ / (4 * L) := ⟨_, rfl⟩
  have cp : 0 < c := by rw [hc]; positivity
  refine ⟨c / (U + 1), by positivity, fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ε / (1 + ε) := ⟨_, rfl⟩
  have σ0 : 0 < σ := by rw [hσ]; positivity
  have sc : 0 < σ * c := mul_pos σ0 cp
  obtain ⟨ρ, ρ0, hρ⟩ := some_bound (by positivity : 0 ≤ 12 * C' * U) (by positivity : 0 < σ * c / 8)
  refine ⟨lasting proper α₁ α₂ β₂ β₁ v (max C₁ 6) (Real.exp (3 * (β₁ - α₁))) ρ δ, lasting_pos a₂ (h₀.1.trans h₀.2).le b₂ tame few ρ0, fun W _ _ _ K₁ hm hf W' _ _ _ h sh self ζ ζ0 => ?_⟩
  obtain ⟨D, flat⟩ := content_flat (sV.of_le (by norm_cast; omega)) (sh.of_le (by norm_cast; omega)) self v0 low rate
  obtain ⟨C₂, C₂0, fast⟩ := Fastnear.fast_near (W := W) wide R0'
  obtain ⟨C₃, C₃0, unseen⟩ := unseen_near (r := r) W' flat (flat.grow h₁') r20 U0 wide R0'
  obtain ⟨L', Kₑ, L0', -, near⟩ := Fieldwide.wide (P := P) (Θ := Θ) (r₂ := r₂) (R₁ := R₁) (α' := (2 * α₂ + β₂) / 3) (β' := (α₂ + 2 * β₂) / 3) flat h₁' (by linarith [h₀.1, h₀.2]) (by linarith [h₀.1, h₀.2]) (by linarith [h₀.1, h₀.2]) R0 (by rw [← hr]; exact rr) (by rw [hr₂]; nlinarith)
  rw [← hr] at near
  refine ⟨min (min (1 / 3) (σ / 2 * c * ζ ^ 2 / (2 * C₃))) (min ((a₀ - α₂) / 3) ((β₂ - a₀) / 3)), ?_, fun d d0 hd τ τ0 => ?_⟩
  · have := h₀.1; have := h₀.2
    refine lt_min (lt_min (by norm_num) (by positivity)) (lt_min ?_ ?_) <;> linarith
  simp only [le_min_iff] at hd
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := hd
  have self' : ∀ (q : Fin (n + 1) → ℝ) u v, ⟪content h q u, v⟫_ℂ = ⟪u, content h q v⟫_ℂ := fun q u v => by
    rw [content, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, self]
  have slow := fun {κ : ℝ} (sign : κ = 1 ∨ κ = -1) => slow_way (m := 2 * (n + 1)) (N := proper) (r := r) (by omega) sV (content_smooth sh) proper_smooth self' a₂ (by linarith [h₀.1, h₀.2] : α₂ < (2 * α₂ + β₂) / 3) (by linarith [h₀.1, h₀.2] : (α₂ + 2 * β₂) / 3 < β₂) b₂ (by linarith [h₀.1, h₀.2]) tame v0 L0' even₀ wide sign R0' hR' δ0 few ρ0 (by positivity : 0 < σ * c * d / (4 * (U + 1))) τ0
  obtain ⟨q, p, M, c', A, H⟩ := slow (.inl rfl)
  obtain ⟨q', p', M', c'', A', H'⟩ := slow (.inr rfl)
  refine ⟨q, p, M, c', A, q', p', M', c'', A', fun η η0 => ?_⟩
  obtain ⟨k1, k11, H⟩ := H η η0
  obtain ⟨k2, -, H'⟩ := H' η η0
  obtain ⟨k3, -, s₁⟩ := slab W (content h) D flat (d / 2) (by positivity) (by linarith) (by linarith)
  obtain ⟨k4, -, s₂⟩ := slab W (content h) D flat d d0 (by linarith) (by linarith)
  obtain ⟨k5, -, s₃⟩ := slab W (content h) D flat (2 * d) (by positivity) (by linarith) (by linarith)
  obtain ⟨k6, -, unseen⟩ := unseen d d0 (by linarith)
  refine ⟨max k1 (max k2 (max k3 (max k4 (max k5 (max k6 (max Kₑ (max K₁ (max ((n + 1) / (d / 2) ^ 2) (max (18 / d) (8 * C₂ * U / (σ * c * d ^ 3))))))))))), k11.trans (le_max_left _ _), fun K hK Ψ Ψ₁ Ψ₂ so st => ?_⟩
  simp only [max_le_iff] at hK
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11'⟩ := hK
  have K1 := k11.trans k1
  have K0 : 0 < K := by linarith
  have cΨ : Continuous Ψ := continuousOn_univ.mp so.cont
  have cΨ₁ : ∀ i, Continuous (Ψ₁ i) := fun i => continuousOn_univ.mp (so.cont₁ i)
  have cn : Continuous fun q => ‖Ψ q‖ ^ 2 := cΨ.norm.pow 2
  have cf : Continuous (full K⁻¹ Ψ Ψ₁) := (continuous_const.mul (continuous_finset_sum _ fun i _ => (cΨ₁ i).norm.pow 2)).add cn
  have less : ∀ a b, ∫ q in box a b r₂, ‖Ψ q‖ ^ 2 ≤ ∫ q in box a b r₂, full K⁻¹ Ψ Ψ₁ q := fun a b => integral_mono (cn.continuousOn.integrableOn_compact (box_compact a b r₂)) (cf.continuousOn.integrableOn_compact (box_compact a b r₂)) fun q => le_add_of_nonneg_left (by positivity)
  have e0 := amount_nonneg K a₀ R₀ Ψ Ψ₁
  have most := (s₁ K k3 Ψ Ψ₁ Ψ₂ so st).1
  obtain ⟨least', whole, up, big⟩ := s₂ K k4 Ψ Ψ₁ Ψ₂ so st
  obtain ⟨-, -, twice, -⟩ := s₃ K k5 Ψ Ψ₁ Ψ₂ so st
  refine ⟨fun e0 => ?_, fun Z zero s₀ k₀ => ?_⟩
  · exact pos_of_mul_pos_right ((mul_pos d0 e0).trans_le least') L0.le
  clear slab s₁ s₂ s₃ slow
  generalize amount K a₀ R₀ Ψ Ψ₁ = e at *
  have de := mul_nonneg d0.le e0
  have whole' := (less α β).trans whole
  have up' : ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ≤ U * (d * e) :=
    (setIntegral_mono_set (cn.continuousOn.integrableOn_compact (box_compact (a₀ - d) (a₀ + d) r₂)) (.of_forall fun _ => sq_nonneg _) (box_less le_rfl le_rfl rr).eventuallyLE).trans ((less _ _).trans up)
  have narrow : (box (a₀ - d) (a₀ + d) (r + 1) : Set (Fin (n + 1) → ℝ)) ⊆ box α₂ β₂ (r + 1) := box_less (by linarith) (by linarith) le_rfl
  have win : ∀ a ∈ (box (a₀ - d) (a₀ + d) (r + 1) : Set (Fin (n + 1) → ℝ)), {q | far (q - a) ≤ R ^ 2} ⊆ box α β r₂ := fun a ha => (Wholeweight.ball_near R0' (narrow ha)).trans inside
  have at0 : ∀ a ∈ (box (a₀ - d) (a₀ + d) (r + 1) : Set (Fin (n + 1) → ℝ)), |a 0 - a₀| ≤ d := fun a ha => abs_le.mpr ⟨by linarith [ha.1.1], by linarith [ha.1.2]⟩
  have quick : ∀ S : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ S, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) ∧ ρ ^ 2 < ∑ i, push K R k₀ x.2 i ^ 2) → ∑ x ∈ S, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ σ * (c * (d * e)) / 4 := fun S hS => by
    have f := fast C' C0' hf ρ ρ0 K K1 d d0 ((div_le_iff₀ d0).mp k10) Ψ Ψ₁ cΨ cΨ₁ so.slope a₀ α β r₂ s₀ k₀ S fun z hz => ⟨at0 _ (hS z hz).1, win _ (hS z hz).1, (hS z hz).2⟩
    exact (quick_near (s := σ * c) C0' C₂0 ρ0 sc d0 K0 e0 hρ k11' twice whole' f).trans (le_of_eq (by ring))
  have quarter : σ * c * d / (4 * (U + 1)) * (U * e) ≤ σ * (c * (d * e)) / 4 := (small_part sc U0 de).trans (le_of_eq (by ring))
  have n₁ := near K k7 Ψ Ψ₁ Ψ₂ so st
  obtain ⟨G, hG, sum⟩ := some_near (r := r) hm d0 (by linarith) K0 k8 k9 cΨ s₀ k₀
  have sum' : c * (d * e) ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) := by rw [hc]; exact part_near L0 c0 most sum
  have share := small_share (ρ := σ / 2) (c := c) C₃0 ζ0 d0 (by linarith) e0 d2
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = lasting (proper (n := n)) α₁ α₂ β₂ β₁ v (max C₁ 6) (Real.exp (3 * (β₁ - α₁))) ρ δ := ⟨_, rfl⟩
  rw [← ht₀] at H H' ⊢
  obtain ⟨G', hG', big', rest⟩ := sort_out (w := fun x => heft K R M₀ Ψ (start K R s₀ k₀ x)) (near := fun x => spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1))
    (good := fun x => Bothways V h α₁ β₁ t₀ M₀ δ τ R η q p M c' A q' p' M' c'' A' K Ψ (start K R s₀ k₀ x) ∧ ‖Z (begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) [])‖ ≤ ζ * ‖Z‖ * ‖begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) []‖) ε0 hG sum' fun F hF => by
      rw [← hσ]
      refine four_kinds (w := fun x => heft K R M₀ Ψ (start K R s₀ k₀ x)) (fun x => ∑ i, push K R k₀ x.2 i ^ 2 ≤ ρ ^ 2) (fun x => Alive 1 V h α₁ β₁ t₀ M₀ δ τ R η q p M c' A K Ψ (start K R s₀ k₀ x)) (fun x => Alive (-1) V h α₁ β₁ t₀ M₀ δ τ R η q' p' M' c'' A' K Ψ (start K R s₀ k₀ x)) F (fun S hS b => quick S fun x hx => ⟨(hF x (hS hx)).1, not_le.mp (b x hx)⟩) (fun S hS b => ?_) (fun S hS b => ?_) fun S hS good => ?_
      · exact (H K k1 Ψ Ψ₁ Ψ₂ so n₁ s₀ k₀ S fun x hx => ⟨narrow (hF x (hS hx)).1, (b x hx).1, fun t => (b x hx).2 (alive t)⟩).trans ((mul_le_mul_of_nonneg_left whole' (by positivity)).trans quarter)
      · exact (H' K k2 Ψ Ψ₁ Ψ₂ so n₁ s₀ k₀ S fun x hx => ⟨narrow (hF x (hS hx)).1, (b x hx).1, fun t => (b x hx).2 (alive t)⟩).trans ((mul_le_mul_of_nonneg_left whole' (by positivity)).trans quarter)
      · exact ((few_seen (Z := Z) (w := fun x : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) => begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) []) (B := C₃ * (d ^ 3 * e)) ζ0 (by positivity) (F := S)
          (fun x hx s => (hF x (hS hx)).2 ⟨⟨alive_forward.mp (good x hx).1, (good x hx).2⟩, s⟩)
          (unseen K k6 Ψ Ψ₁ Ψ₂ so a₀ (by linarith) (by linarith) e e0 big whole' Z zero s₀ k₀ S fun x hx => ⟨(hF x (hS hx)).1, win _ (hF x (hS hx)).1⟩)).trans share).trans (le_of_eq (by ring))
  exact ⟨G', hG', part_of U0 cp ε0 de up' big', rest⟩


section cosmos
variable {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- **A clock that is set at one size of space tells the time after and before, and the histories last a time that is chosen before the clock.** This is `Clockbothways.clock_both` with another order of the choices. The start at the size `a₀` is given by `S`, `y` and `y₁`, without the clock. First come the window `R` and the part `c₀`, then `δ` and `ε`, and then the time `t₀ > 0`. Only then come the clock (`m` levels, the step `ω` of its energy), the energy `g` of the rest and the error `ζ`. After them come the thickness `d ≤ d₀` of the slab, the step `τ`, the packets, `η`, and the least `K₀`.
The conclusions for the state and for the good starts `G` are those of `Clockbothways.clock_both`. By `Across` each history through a good start lasts at least `t₀ - τ` before and after the moment zero. -/
theorem clock_both {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) U) (sQ : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) Q) {Λ D L k : ℝ} (U0 : ∀ f, Λ ≤ U f) (Q0 : ∀ f, 0 ≤ Q f) (D0 : 0 ≤ D) (L0 : 0 ≤ L) (Λ0 : 0 < Λ)
    {α α₁ α₂ β₂ β₁ β a₀ R₀ r : ℝ} (bend : k < Real.exp (2 * α) * Λ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (h₀ : a₀ ∈ Ioo α₂ β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1)
    {S : (Fin n → ℝ) → ℝ} {y y₁ : (Fin n → ℝ) → Y} (sS : ContDiff ℝ (2 * n + 2 : ℕ) S) (sy : ContDiff ℝ (2 * n + 2 : ℕ) y) (sy₁ : ContDiff ℝ (2 * n + 2 : ℕ) y₁) (some : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (y f ≠ 0 ∨ y₁ f ≠ 0))
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k) → 0 < ε → ∃ t₀, 0 < t₀ ∧
      ∀ m : ℕ, m ≠ 0 → ∀ ω : ℝ, ω ≠ 0 → ∀ (g : Y →L[ℂ] Y) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ), ∀ ζ : ℝ, 0 < ζ → ∃ d₀, 0 < d₀ ∧ ∀ d, 0 < d → d ≤ d₀ → ∀ τ, 0 < τ → ∃ q p M c A q' p' M' c' A', ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K →
      ∃ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => joint m g ω) Ψ Ψ₁ Ψ₂ ∧
        (∀ f, Ψ (join a₀ f) = Complex.exp (Complex.I * (K * S f : ℝ)) • set m (y f) ∧ Ψ₁ 0 (join a₀ f) = (Complex.I * K) • Complex.exp (Complex.I * (K * S f : ℝ)) • set m (y₁ f)) ∧
        (∀ Ψ' Ψ₁' Ψ₂', Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => joint m g ω) Ψ' Ψ₁' Ψ₂' → (∀ f, Ψ' (join a₀ f) = Ψ (join a₀ f) ∧ Ψ₁' 0 (join a₀ f) = Ψ₁ 0 (join a₀ f)) → Ψ' = Ψ) ∧
        0 < ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ∧
        ∀ s₀ k₀ : Fin (n + 1) → ℝ, ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1)) ∧ c₀ / (1 + ε) * ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
          (∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) ∧ ¬(Bothways (ours U Q D L k) (fun _ => joint m g ω) α₁ β₁ t₀ M₀ δ τ R η q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) ∧ Fresh m ω ζ (begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) []))) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x)) ∧
          ∃ (x₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℝ → Both m Y) (y₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → Y) (Q₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℝ → Fin (n + 1) → ℝ) (i j : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℕ), ∀ x ∈ G,
            Across (ours U Q D L k) (joint m g ω) α₁ β₁ t₀ τ δ q q' (start K R s₀ k₀ x) (i x) (j x) (Q₀ x) ∧
            (∀ s ∈ Icc 0 (j x * τ), x₀ x s = answer K R (q (j x)) (p (j x)) (M (j x)) (c (j x)) (A (j x)) Ψ (start K R s₀ k₀ x) s) ∧ (∀ s ∈ Icc 0 (i x * τ), x₀ x (-s) = answer K R (q' (i x)) (p' (i x)) (M' (i x)) (c' (i x)) (A' (i x)) Ψ (start K R s₀ k₀ x) s) ∧
            ‖x₀ x 0‖ ^ 2 = heft K R M₀ Ψ (start K R s₀ k₀ x) ∧ ‖x₀ x 0 - set m (y₀ x)‖ ≤ ζ * ‖x₀ x 0‖ ∧
            ∀ s ∈ Icc (-(i x * τ)) (j x * τ), (1 - η - 2 * ζ) * ‖x₀ x 0‖ ≤ ‖hand Y m ω s (x₀ x s)‖ ∧
              ∀ b, ‖hand Y m ω b (x₀ x s) - shown m ω (b - s) • (own g self).go s (y₀ x)‖ ≤ (η + ζ) * ‖x₀ x 0‖ ∧ ‖hand Y m ω b (x₀ x s)‖ ≤ (‖shown m ω (b - s)‖ + η + ζ) * ‖x₀ x 0‖ := by
  have two : ((2 : ℕ) : WithTop ℕ∞) ≤ ((2 * n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_add_left 2 (2 * n)
  have one : ((1 : ℕ) : WithTop ℕ∞) ≤ ((2 * n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 2)
  obtain ⟨P, Θ, good⟩ := Longclock.clock_bounded (R₀ := R₀) (sS.of_le two) (sy.of_le two) (sy₁.of_le one) some (R₀ + 2 * (β - α) + 3 + √n * (R₀ + 2 * (β - α) + 7))
  obtain ⟨v0, low, rate⟩ := ours_positive (β := β) (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) U0 Q0 D0 L0 Λ0 bend
  obtain ⟨R, R0', H⟩ := near_both.{u, u} (ours_smooth sU sQ D L k) v0 low rate P Θ a₁ a₂ h₀ b₂ b₁ R0 hr le_rfl even₀ wide
  obtain ⟨c₁, K₁, c₁0, -, hm⟩ := Longway.missed (W := Y) M₀ R0'
  obtain ⟨C', C0', hf⟩ := Longway.fast (W := Y) wide even₀ R0'
  obtain ⟨c₀, c0, H⟩ := H c₁ C' c₁0 C0'
  refine ⟨R, c₀, R0', c0, fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨t₀, t0, H⟩ := H δ ε δ0 few ε0
  refine ⟨t₀, t0, fun m m0 ω ω0 g self ζ ζ0 => ?_⟩
  have mp := Nat.pos_of_ne_zero m0
  have ss : ∀ {u : (Fin n → ℝ) → Y}, ContDiff ℝ (2 * n + 2 : ℕ) u → ContDiff ℝ (2 * n + 2 : ℕ) fun f => set m (u f) := fun h => ((ContinuousLinearMap.restrictScalarsL ℂ Y (Both m Y) ℝ ℝ) (set m)).contDiff.comp h
  have ne : ∀ {u : Y}, u ≠ 0 → set m u ≠ 0 := fun {u} h z => h (norm_eq_zero.mp (by rw [← set_norm mp u, z, norm_zero]))
  have some' : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (set m (y f) ≠ 0 ∨ set m (y₁ f) ≠ 0) := some.imp fun f h => ⟨h.1, h.2.imp ne ne⟩
  obtain ⟨d₀, d0', H⟩ := H (Both m Y) K₁ (Longclock.missed_both R0' hm m) (Longclock.fast_both R0' hf m) (Both m Y) (fun _ => joint m g ω) contDiff_const (fun _ => both_self self m ω) (ζ / 2) (by positivity)
  refine ⟨d₀, d0', fun d d0 hd τ τ0 => ?_⟩
  have H := H d d0 hd
  obtain ⟨q, p, M, c, A, q', p', M', c', A', H⟩ := H τ τ0
  refine ⟨q, p, M, c, A, q', p', M', c', A', fun η η0 => ?_⟩
  obtain ⟨K₀, K1, H⟩ := H η η0
  refine ⟨K₀, K1, fun K hK => ?_⟩
  have K0' : 0 < K := by linarith
  have K0 : K ≠ 0 := K0'.ne'
  have sV : ContDiff ℝ (2 * n + 2 : ℕ) (ours U Q D L k) := ours_smooth (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) D L k
  have sE : ContDiff ℝ (2 * n + 2 : ℕ) (content (n := n) fun _ => joint m g ω) := content_smooth contDiff_const
  obtain ⟨Ψ, Ψ₁, Ψ₂, so, st⟩ := every_start K0 sV sE a₀ (fast_smooth K sS (ss sy)) ((fast_smooth K sS (ss sy₁)).const_smul (Complex.I * (K : ℂ)))
  have b := good m mp K a₀ (K1.trans hK) Ψ Ψ₁ Ψ₂ ((same_equation K0).mp so).1 (fun f => (st f).1) fun f => (st f).2
  have full : 0 < amount K a₀ R₀ Ψ Ψ₁ := by
    refine amount_pos K0' (continuousOn_univ.mp so.cont) (fun i => continuousOn_univ.mp (so.cont₁ i)) (some'.imp fun f h => ⟨h.1, h.2.imp (fun h => ?_) fun h => ?_⟩)
    · rw [(st f).1]; exact smul_ne_zero (Complex.exp_ne_zero _) h
    · rw [(st f).2]; exact smul_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast K0)) (smul_ne_zero (Complex.exp_ne_zero _) h)
  obtain ⟨there, H⟩ := H K hK Ψ Ψ₁ Ψ₂ so b
  refine ⟨Ψ, Ψ₁, Ψ₂, so, st, fun Ψ' Ψ₁' Ψ₂' so' st' => (only_one K0 sV.continuous sE.continuous so' so st').1, there full, fun s₀ k₀ => ?_⟩
  have zero : ∀ f, unset Y m ω (Ψ (join a₀ f)) = 0 ∧ unset Y m ω (Ψ₁ 0 (join a₀ f)) = 0 := fun f => by
    have e₁ : Ψ (join a₀ f) = Complex.exp (Complex.I * (K * S f : ℝ)) • set m (y f) := (st f).1
    have e₂ : Ψ₁ 0 (join a₀ f) = (Complex.I * K) • Complex.exp (Complex.I * (K * S f : ℝ)) • set m (y₁ f) := (st f).2
    rw [e₁, e₂, map_smul, map_smul, map_smul, unset_set m0, unset_set m0]
    simp
  obtain ⟨G, hG, sum, rest⟩ := H (unset Y m ω) zero s₀ k₀
  have fresh : ∀ w : Both m Y, ‖unset Y m ω w‖ ≤ ζ / 2 * ‖unset Y m ω‖ * ‖w‖ → Fresh m ω ζ w := fun w h => by
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := mul_le_mul_of_nonneg_left (unset_le (Y := Y) m0 ω0) (by positivity : 0 ≤ ζ / 2)
    linarith
  refine ⟨G, fun x hx => (hG x hx).1, sum, fun F hF => rest F fun x hx => ⟨(hF x hx).1, fun h => (hF x hx).2 ⟨h.1, fresh _ h.2⟩⟩, ?_⟩
  have v0' := v0
  have each : ∀ x, ∃ (X : ℝ → Both m Y) (y₀ : Y) (Q₀ : ℝ → Fin (n + 1) → ℝ) (i j : ℕ), x ∈ G → Reads (ours U Q D L k) g self m ω α₁ β₁ t₀ M₀ δ τ R η ζ q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) X y₀ Q₀ i j := fun x => by
    by_cases hx : x ∈ G
    · obtain ⟨X, y₀, Q₀, i, j, r⟩ := reads m0 ω0 self (ours_smooth (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) D L k) v0' (fun q hq => low q ⟨a₁.le.trans hq.1, hq.2.trans b₁.le⟩) (fun q hq => rate q ⟨a₁.le.trans hq.1, hq.2.trans b₁.le⟩) few τ0.le (hG x hx).2.1 (fresh _ (hG x hx).2.2)
      exact ⟨X, y₀, Q₀, i, j, fun _ => r⟩
    · exact ⟨0, 0, 0, 0, 0, fun h => absurd h hx⟩
  choose X y₀ Q₀ i j r using each
  exact ⟨X, y₀, Q₀, i, j, fun x hx => r x hx⟩

end cosmos

#print axioms lasting_pos
#print axioms slow_way
#print axioms some_near
#print axioms unseen_near
#print axioms four_kinds
#print axioms small_edge
#print axioms small_part
#print axioms part_of
#print axioms part_near
#print axioms quick_near
#print axioms some_bound
#print axioms near_both
#print axioms clock_both
end Nearclock
