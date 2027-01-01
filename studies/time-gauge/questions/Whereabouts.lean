import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- What is a place? The places of a space can be told from the functions on it, if one knows no more than which functions are nowhere negative. Kaplansky showed this for all continuous functions on a closed space. Here it is shown in a form that holds for smooth functions and for open space too. -/
namespace Whereabouts
open Set Filter Topology

variable {X Y N M : Type*} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y] [T1Space Y] [AddCommGroup N] [Module ℝ N] [AddCommGroup M] [Module ℝ M]

/-- **The functions on a space.** Every element `n` of `N` is a continuous function `f n`, which is zero outside some bounded part of space. Products of such functions are such functions. And near every place there is one that is positive there, negative nowhere, and zero farther away.
    All continuous functions with bounded support are like this, and all smooth ones on a smooth space of any dimension. If the space is closed, every function has bounded support. -/
structure Functions (f : N →ₗ[ℝ] C(X, ℝ)) : Prop where
  inj : Function.Injective f
  near : ∀ a, HasCompactSupport (f a)
  mul : ∀ a b, ∃ c, f c = f a * f b
  bump : ∀ x, ∀ U ∈ 𝓝 x, ∃ a, (∀ z, 0 ≤ f a z) ∧ 0 < f a x ∧ ∀ z, z ∉ U → f a z = 0

variable {f : N →ₗ[ℝ] C(X, ℝ)} {g : M →ₗ[ℝ] C(Y, ℝ)} {S : N ≃ₗ[ℝ] M}

omit [T1Space X] in
/-- Finitely many functions add up to more than one on a bounded part of space. -/
theorem above {K : Set X} (hK : IsCompact K) (n : X → N) (pos : ∀ x z, 0 ≤ f (n x) z) (up : ∀ x, 0 < f (n x) x) : ∃ (A : Finset X) (c : ℝ), 0 < c ∧ ∀ z ∈ K, 1 ≤ c * f (∑ x ∈ A, n x) z := by
  obtain ⟨A, hA⟩ := hK.elim_finite_subcover (fun x => {z | 0 < f (n x) z}) (fun x => isOpen_lt continuous_const (f (n x)).continuous) fun x _ => mem_iUnion.mpr ⟨x, up x⟩
  have p : ∀ z ∈ K, 0 < f (∑ x ∈ A, n x) z := fun z hz => by
    obtain ⟨x, hx, h⟩ := mem_iUnion₂.mp (hA hz)
    rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_pos' (fun x _ => pos x z) ⟨x, hx, h⟩
  obtain ⟨c, hc⟩ := (hK.image_of_continuousOn ((f (∑ x ∈ A, n x)).continuous.continuousOn.inv₀ fun z hz => (p z hz).ne')).bddAbove
  refine ⟨A, max c 1, lt_max_of_lt_right one_pos, fun z hz => ?_⟩
  have := (hc ⟨z, hz, rfl⟩).trans (le_max_left c 1)
  have : (f (∑ x ∈ A, n x) z)⁻¹ ≤ max c 1 := this
  rwa [inv_le_iff_one_le_mul₀ (p z hz)] at this

omit [T1Space X] in
/-- A function with bounded support is not more than some number. -/
theorem Functions.most (F : Functions f) (a : N) : ∃ c : ℝ, 0 < c ∧ ∀ z, f a z ≤ c := by
  obtain ⟨c, hc⟩ := ((F.near a).isCompact.image (f a).continuous).bddAbove
  refine ⟨max c 1, lt_max_of_lt_right one_pos, fun z => ?_⟩
  by_cases h : z ∈ tsupport (f a)
  · exact (hc ⟨z, h, rfl⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport h]; exact (one_pos.le).trans (le_max_right _ _)

omit [T1Space Y] in
omit [T1Space X] in
/-- For every place `y` of the one space there is a place `x` of the other one where all nonnegative functions vanish that vanish at `y`. -/
theorem shadow (order : ∀ n, (∀ x, 0 ≤ f n x) ↔ ∀ y, 0 ≤ g (S n) y) (F : Functions f) (G : Functions g) (y : Y) : ∃ x, ∀ n, (∀ x, 0 ≤ f n x) → g (S n) y = 0 → f n x = 0 := by
  by_contra no
  push_neg at no
  choose n pos van ne using no
  obtain ⟨m, -, my, -⟩ := G.bump y univ univ_mem
  obtain ⟨A, c, c0, h⟩ := above (F.near (S.symm m)).isCompact n pos fun x => lt_of_le_of_ne (pos x x) (ne x).symm
  obtain ⟨B, B0, hB⟩ := F.most (S.symm m)
  have s0 : ∀ z, 0 ≤ f (∑ x ∈ A, n x) z := fun z => by rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply]; exact Finset.sum_nonneg fun x _ => pos x z
  have := (order ((B * c) • (∑ x ∈ A, n x) - S.symm m)).mp (fun z => by
    rw [map_sub, map_smul]
    show 0 ≤ B * c * f (∑ x ∈ A, n x) z - f (S.symm m) z
    by_cases hz : z ∈ tsupport (f (S.symm m))
    · nlinarith [h z hz, hB z]
    · rw [image_eq_zero_of_notMem_tsupport hz, sub_zero]; exact mul_nonneg (by positivity) (s0 z)) y
  rw [map_sub, map_smul, S.apply_symm_apply, map_sub, map_smul] at this
  have this : 0 ≤ B * c * g (S (∑ x ∈ A, n x)) y - g m y := this
  rw [map_sum, map_sum, ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_eq_zero fun x _ => van x] at this
  linarith

omit [T1Space X] [T1Space Y] in
theorem back (order : ∀ n, (∀ x, 0 ≤ f n x) ↔ ∀ y, 0 ≤ g (S n) y) (m : M) : (∀ y, 0 ≤ g m y) ↔ ∀ x, 0 ≤ f (S.symm m) x := by
  have := order (S.symm m)
  rw [S.apply_symm_apply] at this
  exact this.symm

omit [T1Space X] in
/-- The value at `y` after the change is the value at one place `x` before it, times a positive factor. -/
theorem value (order : ∀ n, (∀ x, 0 ≤ f n x) ↔ ∀ y, 0 ≤ g (S n) y) (F : Functions f) (G : Functions g) (y : Y) : ∃ (x : X) (h : ℝ), 0 < h ∧ ∀ n, g (S n) y = h * f n x := by
  obtain ⟨x, hx⟩ := shadow order F G y
  obtain ⟨z, hz⟩ := shadow (S := S.symm) (back order) G F x
  -- The way back leads to the same place.
  have zy : z = y := by
    by_contra ne
    obtain ⟨b, p, bz, van⟩ := G.bump z {y}ᶜ (isOpen_compl_singleton.mem_nhds ne)
    exact bz.ne' (hz b p (hx _ ((back order b).mp p) (by rw [S.apply_symm_apply]; exact van y fun h => h rfl)))
  subst zy
  have key : ∀ n, f n x = 0 → g (S n) z = 0 := fun n hn => by
    obtain ⟨q, hq⟩ := F.mul n n
    have qv : ∀ w, f q w = f n w * f n w := fun w => by rw [hq]; rfl
    have q0 : g (S q) z = 0 := by
      have p : ∀ w, 0 ≤ f q w := fun w => by rw [qv]; exact mul_self_nonneg _
      exact hz (S q) ((order q).mp p) (by rw [S.symm_apply_apply, qv, hn, zero_mul])
    -- A function `e` that is at least one where `n` is not zero.
    obtain ⟨e, e0, e1⟩ : ∃ e, (∀ w, 0 ≤ f e w) ∧ ∀ w ∈ tsupport (f n), 1 ≤ f e w := by
      choose a apos aup _ using fun x : X => F.bump x univ univ_mem
      obtain ⟨A, c, c0, h⟩ := above (F.near n).isCompact a apos aup
      refine ⟨c • ∑ x ∈ A, a x, fun w => ?_, fun w hw => by rw [map_smul]; exact h w hw⟩
      rw [map_smul, map_sum]
      show 0 ≤ c * (∑ x ∈ A, f (a x)) w
      rw [ContinuousMap.coe_sum, Finset.sum_apply]; exact mul_nonneg c0.le (Finset.sum_nonneg fun x _ => apos x w)
    have G0 : 0 ≤ g (S e) z := (order e).mp e0 z
    -- `2 r n ≤ r² e + n²` for both signs of `r`.
    have b : ∀ r : ℝ, 2 * r * g (S n) z ≤ r * r * g (S e) z := fun r => by
      have := (order ((r * r) • e + q - (2 * r) • n)).mp (fun w => by
        rw [map_sub, map_add, map_smul, map_smul]
        show 0 ≤ r * r * f e w + f q w - 2 * r * f n w
        rw [qv]
        by_cases hw : w ∈ tsupport (f n)
        · nlinarith [mul_self_nonneg (r - f n w), mul_nonneg (mul_self_nonneg r) (sub_nonneg.mpr (e1 w hw))]
        · rw [image_eq_zero_of_notMem_tsupport hw]; nlinarith [mul_nonneg (mul_self_nonneg r) (e0 w)]) z
      rw [map_sub, map_add, map_smul, map_smul, map_sub, map_add, map_smul, map_smul] at this
      have : 0 ≤ r * r * g (S e) z + g (S q) z - 2 * r * g (S n) z := this
      linarith
    by_contra ne
    set u := g (S n) z with hu
    set v := g (S e) z with hv
    have := b (u / (v + 1))
    have v1 : 0 < v + 1 := by linarith
    have u2 : 0 < u * u := mul_self_pos.mpr ne
    rw [show 2 * (u / (v + 1)) * u = 2 * (u * u) / (v + 1) by ring, show u / (v + 1) * (u / (v + 1)) * v = u * u * v / (v + 1) / (v + 1) by ring, div_le_div_iff_of_pos_right v1, le_div_iff₀ v1] at this
    nlinarith
  obtain ⟨a, ap, ax, -⟩ := F.bump x univ univ_mem
  have pos : 0 < g (S a) z := lt_of_le_of_ne ((order a).mp ap z) fun h => ax.ne' (hx a ap h.symm)
  refine ⟨x, g (S a) z / f a x, div_pos pos ax, fun n => ?_⟩
  have := key (n - (f n x / f a x) • a) (by rw [map_sub, map_smul]; show f n x - f n x / f a x * f a x = 0; rw [div_mul_cancel₀ _ ax.ne', sub_self])
  rw [map_sub, map_smul, map_sub, map_smul] at this
  have : g (S n) z - f n x / f a x * g (S a) z = 0 := this
  rw [div_mul_eq_mul_div, mul_comm (g (S a) z), ← div_mul_eq_mul_div]
  linarith

omit [T1Space X] [T1Space Y] in
/-- The place that belongs to `y` changes without jumps. -/
theorem moves (F : Functions f) {τ : Y → X} {h : Y → ℝ} (pos : ∀ y, 0 < h y) (e : ∀ n y, g (S n) y = h y * f n (τ y)) : Continuous τ := by
  refine continuous_iff_continuousAt.mpr fun y U hU => ?_
  obtain ⟨a, -, up, van⟩ := F.bump (τ y) U hU
  have o : IsOpen {z | 0 < g (S a) z} := isOpen_lt continuous_const (g (S a)).continuous
  show τ ⁻¹' U ∈ 𝓝 y
  refine mem_of_superset (o.mem_nhds (by show 0 < g (S a) y; rw [e]; exact mul_pos (pos y) up)) fun z hz => ?_
  by_contra no
  have hz : 0 < g (S a) z := hz
  rw [e, van _ no, mul_zero] at hz
  exact lt_irrefl _ hz

/-- **The places come out.** Let a linear change take the functions on the space `X` to the functions on the space `Y`, and let it keep which functions are nowhere negative. Then it is a move of space together with a positive factor at every place. So the places are the same, and also which of them are near each other. -/
theorem place (order : ∀ n, (∀ x, 0 ≤ f n x) ↔ ∀ y, 0 ≤ g (S n) y) (F : Functions f) (G : Functions g) : ∃ (τ : Y ≃ₜ X) (h : C(Y, ℝ)), (∀ y, 0 < h y) ∧ ∀ n y, g (S n) y = h y * f n (τ y) := by
  choose τ h pos hτ using value order F G
  choose σ k pos' hσ using value (S := S.symm) (back order) G F
  have u : ∀ x, τ (σ x) = x := fun x => by
    by_contra ne
    obtain ⟨a, -, up, van⟩ := F.bump x {τ (σ x)}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm ne))
    have := hσ x (S a)
    rw [S.symm_apply_apply, hτ, van _ fun h => h rfl, mul_zero, mul_zero] at this
    exact up.ne' this
  have v : ∀ y, σ (τ y) = y := fun y => by
    by_contra ne
    obtain ⟨b, -, up, van⟩ := G.bump y {σ (τ y)}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm ne))
    have := hτ y (S.symm b)
    rw [S.apply_symm_apply, hσ, van _ fun h => h rfl, mul_zero, mul_zero] at this
    exact up.ne' this
  have ct := moves F pos fun n y => hτ y n
  have ch : Continuous h := continuous_iff_continuousAt.mpr fun y => by
    obtain ⟨a, -, up, -⟩ := F.bump (τ y) univ univ_mem
    have c : ContinuousAt (fun z => g (S a) z / f a (τ z)) y := (g (S a)).continuous.continuousAt.div ((f a).continuous.comp ct).continuousAt up.ne'
    refine c.congr ?_
    filter_upwards [((isOpen_lt continuous_const ((f a).continuous.comp ct)).mem_nhds up)] with z hz
    have hz : 0 < f a (τ z) := hz
    rw [hτ, mul_div_cancel_right₀ _ hz.ne']
  exact ⟨⟨⟨τ, σ, v, u⟩, ct, moves (S := S.symm) G pos' fun n y => hσ y n⟩, ⟨h, ch⟩, pos, fun n y => hτ y n⟩

omit [T1Space X] [T1Space Y] in
/-- **What is smooth comes out too.** Let there be a function that is one near the place `τ y`. Then every function on `X`, seen from `Y`, is near `y` the ratio of two functions on `Y`, and the lower one is positive there. So if `X` and `Y` are smooth spaces, `N` and `M` are the smooth functions with bounded support, then `τ` and its inverse are smooth. -/
theorem smooth {τ : Y ≃ₜ X} {h : C(Y, ℝ)} (pos : ∀ y, 0 < h y) (e : ∀ n y, g (S n) y = h y * f n (τ y)) (y : Y) (one : ∃ a, ∀ᶠ x in 𝓝 (τ y), f a x = 1) (n : N) : ∃ m k : M, ∀ᶠ z in 𝓝 y, 0 < g k z ∧ f n (τ z) = g m z / g k z := by
  obtain ⟨a, ha⟩ := one
  refine ⟨S n, S a, (τ.continuous.continuousAt.eventually ha).mono fun z hz => ?_⟩
  rw [e, e, hz, mul_one]
  exact ⟨pos z, by rw [mul_div_cancel_left₀ _ (pos z).ne']⟩

#print axioms value
#print axioms place
#print axioms smooth
end Whereabouts
