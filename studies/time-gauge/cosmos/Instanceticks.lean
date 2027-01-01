import Clockticks

/- **One universe and one start for which `Clockticks.ticks` says something.**

`Clockticks.ticks` has many hypotheses and many choices. This file writes down one universe and one start in numbers and checks that all hypotheses hold together, and that what the theorem speaks about is not empty.

The universe has one field and only the energy of empty space: `U = 1`, `Q = 0`, no matter, no light, flat space. Its potential is `exp (6 a)`. The sizes go from `α = -3` to `β = 3`, the histories are followed between `α₁ = -2` and `β₁ = 2`, the starts lie between `α₂ = -1` and `β₂ = 1`, and the clock is set at `a₀ = 0`. The rest is one complex number. The start is `Ψ = set m 1` at the size `0` for all values of the field, with the slope `0`. It does not depend on `K`. The window of the fields is `R₀ = 1`, so `r = 8`. The packets have the width `M₀ = i`. The numbers `δ = exp (-31)` and `ε = 1` are allowed.

**What is proved.** `some_start`. For this universe there are a time `t₀ > 0` and, for every number `N` of steps and every error `e`, a clock, a slab, a `K`, the state, and one start `z` in the slab with a positive weight that tells the time with `N` steps of the length `t₀ / N` (`Clockticks.Tells`). For this one start the two sums of `ticks` hold at every mark `i₀ t₀ / N`. So the hypotheses of `ticks` can be met together, the set `G` is not empty, and the third conclusion holds for one history alone.

**What this does not show.** No number is computed: `t₀`, `c₀`, the clock, the thickness of the slab and `K` are only known to exist. With `ε = 1` the starts that do not tell the time may weigh as much as those that do. -/
namespace Instanceticks
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Anypart Manystarts Manytones Mostof Mostgood Everyfield Fieldlocal Fieldhistories Allthrough Likeours Fieldexists Anystart Clockbeside Clockinside Nearsize Nearstarts Clockset Fieldway Backwards Anydirection Clockback Wholehistory Clockbothways Zeromark Clockticks
open Fieldenergy (join)

/-- The potential of the universe: only the energy of empty space. -/
noncomputable def pot : (Fin (1 + 1) → ℝ) → ℝ := ours (fun _ : Fin 1 → ℝ => (1 : ℝ)) (fun _ => 0) 0 0 0

/-- The width of the packets. -/
noncomputable def width : Fin (1 + 1) → Fin (1 + 1) → ℂ := fun i j => if i = j then Complex.I else 0

theorem width_even (i j : Fin (1 + 1)) : width i j = width j i := by
  simp only [width, eq_comm]

theorem width_wide (x : Fin (1 + 1) → ℝ) (hx : x ≠ 0) : 0 < ∑ i, ∑ j, x i * (width i j).im * x j := by
  have e : ∀ i, ∑ j, x i * (width i j).im * x j = x i * x i := fun i => by
    rw [Finset.sum_eq_single i]
    · simp [width]
    · intro j _ ne
      simp [width, ne.symm]
    · intro h
      exact absurd (Finset.mem_univ i) h
  simp only [e]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- The number `δ = exp (-31)` is allowed for this range of sizes. -/
theorem delta_fits : Real.exp (3 * ((2 : ℝ) - -2)) * Real.exp (-31) < Real.exp (4 * (-3 : ℝ)) * (Real.exp (2 * (-3 : ℝ)) * 1 - 0) := by
  rw [sub_zero, mul_one, ← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp]
  norm_num

/-- One of finitely many weights is positive if their sum is. -/
theorem one_heavy {X : Type*} {G : Finset X} {w : X → ℝ} (h : 0 < ∑ x ∈ G, w x) : ∃ x ∈ G, 0 < w x := by
  by_contra no
  push_neg at no
  exact absurd h (not_lt.mpr (Finset.sum_nonpos no))

/-- **For this universe and this start the theorem is not empty.** There is a time `t₀ > 0`. For every number `N` of steps and every error `e` there are a clock with `m` levels and the rate `ω` so that, for every energy `g` of the rest, there are a slab of the thickness `d`, a `K`, a state `Ψ` with the start `set m 1` at the size `0`, and a start `z` within `d` of the size `0` with a positive weight that tells the time with `N` steps of the length `t₀ / N`. At each mark `i₀ t₀ / N` the clock shows this mark with at least the part `1 - e` of the weight of `z`, and the answers of this one history at all moments `i t₀ / N` with `|i| < N` add up to the answer of the rest at the start, moved by its own energy for the time `i₀ t₀ / N`, up to the part `e` of the weight. -/
theorem some_start : ∃ R c₀ t₀ : ℝ, 0 < R ∧ 0 < c₀ ∧ 0 < t₀ ∧ ∀ N : ℕ, 0 < N → ∀ e : ℝ, 0 < e → ∃ ω, 0 < ω ∧ ∃ m : ℕ, 0 < m ∧
    ∀ (g : ℂ →L[ℂ] ℂ) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ), ∃ d τ K : ℝ, 0 < d ∧ ∃ q p M c A q' p' M' c' A', ∃ Ψ : (Fin (1 + 1) → ℝ) → Both m ℂ, (∀ f, Ψ (join 0 f) = set m (1 : ℂ)) ∧
      ∃ z X y₀ Q₀ i j, 0 < heft K R width Ψ z ∧ |z.1 0| ≤ d ∧
        Tells pot g self m ω (-2) 2 0 t₀ width (Real.exp (-31)) τ R e (t₀ / N) N q p M c A q' p' M' c' A' K Ψ z X y₀ Q₀ i j ∧
        ∀ i₀ ∈ Finset.Ioo (-(N : ℤ)) N, (1 - e) * heft K R width Ψ z ≤ all_asked (hand ℂ m ω) (ContinuousLinearMap.id ℂ ℂ) X (t₀ / N) N (i₀ * (t₀ / N)) ∧
          ∀ B : ℂ →L[ℂ] ℂ, ‖B‖ ≤ 1 → |all_asked (hand ℂ m ω) B X (t₀ / N) N (i₀ * (t₀ / N)) - (⟪(own g self).go (i₀ * (t₀ / N)) y₀, B ((own g self).go (i₀ * (t₀ / N)) y₀)⟫_ℂ).re| ≤ e * heft K R width Ψ z := by
  obtain ⟨R, c₀, R0, c0, H⟩ := ticks (n := 1) (Y := ℂ) (U := fun _ => (1 : ℝ)) (Q := fun _ => (0 : ℝ)) contDiff_const contDiff_const (Λ := 1) (D := 0) (L := 0) (k := 0) (fun _ => le_rfl) (fun _ => le_rfl) le_rfl le_rfl one_pos
    (α := -3) (α₁ := -2) (α₂ := -1) (β₂ := 1) (β₁ := 2) (β := 3) (a₀ := 0) (R₀ := 1) (r := 8) (by positivity) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) zero_le_one (by norm_num)
    (S := fun _ => (0 : ℝ)) (y := fun _ => (1 : ℂ)) (y₁ := fun _ => (0 : ℂ)) contDiff_const contDiff_const contDiff_const ⟨0, by simp, Or.inl one_ne_zero⟩ width_even width_wide
  obtain ⟨t₀, t0, H⟩ := H (Real.exp (-31)) 1 (Real.exp_pos _) delta_fits one_pos
  refine ⟨R, c₀, t₀, R0, c0, t0, fun N N0 e e0 => ?_⟩
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  obtain ⟨ω, ω0, m, m0, H⟩ := H N N0 (t₀ / N) (div_pos t0 N0') (mul_div_cancel₀ t₀ N0'.ne').le e e0
  refine ⟨ω, ω0, m, m0, fun g self => ?_⟩
  obtain ⟨d, d0, H⟩ := H m le_rfl g self
  obtain ⟨q, p, M, c, A, q', p', M', c', A', K, -, H⟩ := H d d0 le_rfl (t₀ / N) (div_pos t0 N0') le_rfl
  obtain ⟨Ψ, Ψ₁, Ψ₂, -, st, -, there, H⟩ := H K le_rfl
  obtain ⟨G, hG, sum, -, X, y₀, Q₀, i, j, tell, said⟩ := H 0 0
  obtain ⟨x, hx, heavy⟩ := one_heavy (lt_of_lt_of_le (mul_pos (by positivity) there) sum)
  refine ⟨d, t₀ / N, K, d0, q, p, M, c, A, q', p', M', c', A', Ψ, fun f => by simpa using (st f).1, start K R 0 0 x, X x, y₀ x, Q₀ x, i x, j x, heavy, ?_, tell x hx, fun i₀ hi₀ => ?_⟩
  · have := within (hG x hx).1
    simpa using this
  · have h := said {x} (Finset.singleton_subset_iff.mpr hx) i₀ hi₀
    simp only [Finset.sum_singleton] at h
    exact h

#print axioms width_even
#print axioms width_wide
#print axioms delta_fits
#print axioms one_heavy
#print axioms some_start
end Instanceticks
