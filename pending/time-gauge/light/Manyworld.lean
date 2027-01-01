import Strongwaves
import Sharedtime

/- **A closed universe in one state that never changes, in which every one of many waves is strong.** `Strongstate.strong_there` shows this for one wave. Here the matter with finitely many levels acts on all waves of a finite set `s`. The universe has a size as well, and one further wave `o` with the frequency `2` that belongs to the size. The state obeys the law of the whole exactly: nothing in it ever changes (`strong_worlds`). A constant energy `e` of the matter is set to fit, and its size is at most one. -/
namespace Manyworld
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap MeasureTheory
open OneTime (turn turn_add)
open Inlight (Evolves)
open Stored (Store chance same at_smul chance_all)
open Waveclocks (Field law beside energy take)
open Truecounts (dim dim_at weigh weigh_at put_at put_none size_at)
open Truelight (glow)
open Populated (sizes does)
open Anymatter (world floor floors world_rests world_goes world_one world_norm raise raise_at raise_dim dim_put floor_does floor_back)
open Strongstate (later later_at later_cont Lone)
open Strongwaves

section energy_
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [InnerProductSpace ℂ W] [Countable κ] in
theorem mark_small (A : Set (κ →₀ ℕ)) [DecidablePred (· ∈ A)] (n : κ →₀ ℕ) : ‖(if n ∈ A then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp

/-- The chance of `A` is the square of the length of the part of the state in `A`. -/
theorem chance_part (A : Set (κ →₀ ℕ)) [DecidablePred (· ∈ A)] (v : Field κ W) : chance A v = ‖weigh (fun n => if n ∈ A then (1 : ℂ) else 0) (mark_small A) v‖ ^ 2 := by
  rw [size_at, chance, ← integral_indicator MeasurableSet.of_discrete]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
  simp only [weigh_at, Set.indicator_apply]
  split_ifs <;> simp

variable [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {H : Field κ W →L[ℂ] Field κ W} {h : W →L[ℂ] W} {Φ : Field κ W} {E : ℝ}

/-- **The energy of a state with many quanta is not below zero.** With a chance of more than `p` the quanta have at least the energy `Y`, and `p (Y - ‖h‖)` is larger than the bound `C` of the interaction. -/
theorem energy_above (hU : Evolves (law f R) U fun _ => H) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (rest : ∀ t, U t Φ = turn (-E * t) • Φ) {A : Set (κ →₀ ℕ)} {Y C p : ℝ} (hC : ‖H Φ‖ ≤ C) (much : ∀ n ∈ A, Y ≤ energy f n) (p0 : 0 < p) (p1 : p ≤ 1) (hp : p < chance A Φ) (large : C < p * (Y - ‖h‖)) : 0 ≤ E := by
  classical
  by_contra neg
  push_neg at neg
  have C0 : 0 ≤ C := (norm_nonneg _).trans hC
  have b0 : 0 < Y - ‖h‖ := by
    by_contra no
    nlinarith
  have le : ‖weigh (fun n => if n ∈ A then (1 : ℂ) else 0) (mark_small A) Φ‖ ≤ (Y - ‖h‖)⁻¹ * ‖H Φ‖ := Truecounts.norm_le_at fun n => by
    rw [weigh_at]
    split_ifs with hn
    · rw [one_smul, inv_mul_eq_div, le_div_iff₀ b0, ← Mattermoves.balance hU hh rest n]
      have k1 := norm_sub_norm_le (((E - energy f n : ℝ) : ℂ) • Φ n) (h (Φ n))
      have k2 := h.le_opNorm (Φ n)
      have k3 : Y ≤ |E - energy f n| := by
        rw [abs_of_neg (by linarith [much n hn, norm_nonneg h])]
        linarith [much n hn]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at k1
      nlinarith [mul_le_mul_of_nonneg_right k3 (norm_nonneg (Φ n))]
    · rw [zero_smul, norm_zero]
      positivity
  rw [inv_mul_eq_div, le_div_iff₀ b0] at le
  rw [chance_part] at hp
  set y := ‖weigh (fun n => if n ∈ A then (1 : ℂ) else 0) (mark_small A) Φ‖
  have y0 : 0 ≤ y := norm_nonneg _
  have py : p < y := by
    by_contra no
    nlinarith
  nlinarith [mul_lt_mul_of_pos_right py b0]
end energy_

section world_
variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {f : κ → ℝ} {o : κ} {s : Finset κ}

/-- The mean strength of a wave of the light is the same in the universe with a size. -/
theorem world_mean (M : ℕ) {K : ℕ} (K0 : K ≠ 0) {k : κ} (ok : k ≠ o) (N : ℕ) (Ψ : Field κ Q) : ⟪world floor o M K Ψ, dim k N (world floor o M K Ψ)⟫_ℂ = ⟪Ψ, dim k N Ψ⟫_ℂ := by
  rw [world_goes (X' := dim k N) (fun m v => raise_dim m k N v) (fun i v => dim_put N (Finsupp.single_eq_of_ne ok) v), world_one (floors (fun _ => LinearIsometryEquiv.refl ℂ Q) 0) M K0]

/-- The chance of a property of the quanta is the same, if it does not depend on the wave of the size. -/
theorem world_chance (M : ℕ) {K : ℕ} (K0 : K ≠ 0) {A : Set (κ →₀ ℕ)} (free : ∀ n i, n + Finsupp.single o i ∈ A ↔ n ∈ A) (Ψ : Field κ Q) : chance A (world floor o M K Ψ) = chance A Ψ := by
  classical
  rw [chance_part, chance_part, world_goes (X' := weigh (fun n => if n ∈ A then (1 : ℂ) else 0) (mark_small A)) (fun m v => same fun n => by rw [weigh_at, raise_at, raise_at, weigh_at, map_smul]) (fun i v => same fun n => ?_), world_norm (floors (fun _ => LinearIsometryEquiv.refl ℂ Q) 0) M K0]
  by_cases h : Finsupp.single o i ≤ n
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + Finsupp.single o i := ⟨n - Finsupp.single o i, (tsub_add_cancel_of_le h).symm⟩
    rw [put_at, weigh_at, weigh_at, put_at]
    simp only [free]
  · rw [put_none _ _ h, weigh_at, put_none _ _ h, smul_zero]

/-- **A closed universe with matter and light in one state `Φ` that never changes, in which every wave of `s` is strong.** `U` is the law of the whole: the size, the matter with the law `P`, and all waves. The matter acts on the waves of `s` by `g`. Every wave of `s` has at least the strength `σ`. With a chance of more than `p`, each wave `k` of `s` has at least `x * N k` and at most `N k` quanta, for all these waves at once. -/
structure Bright (f : κ → ℝ) (s : Finset κ) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (g : κ → Q →L[ℂ] Q) (N : κ → ℕ) (σ x p : ℝ) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (Φ : Field κ (Field Unit Q)) : Prop where
  law : Evolves (law f (sizes P)) U fun _ => glow (does g) N s
  one : ‖Φ‖ = 1
  still : ∀ t, U t Φ = Φ
  strong : ∀ k ∈ s, σ ≤ (⟪Φ, dim k (N k) Φ⟫_ℂ).re
  quanta : p < chance {n | ∀ k ∈ s, x * N k ≤ n k ∧ n k ≤ N k} Φ

/-- The interaction depends only on what the matter does to the waves of `s`. -/
theorem glow_same {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {g g' : κ → W →L[ℂ] W} (h : ∀ k ∈ s, g k = g' k) (N : κ → ℕ) : glow g N s = glow g' N s := by
  rw [glow, glow]
  exact Finset.sum_congr rfl fun k hk => by rw [h k hk]

/-- **For all large units there is a closed universe in one state that never changes, in which every one of many waves is strong.** The matter has finitely many levels, the energy `h`, and any interactions `g k` with the waves of `s`. These have any positive frequencies. The wave `o` is not in `s` and has the frequency `2` of the size. `q` is the largest factor between the energies `f k * N k` of the units, and `ε` is any number between zero and one. If the smallest of these energies is at least `F₀`, there is a universe as in `Bright`. The strength `low q d ε` depends only on `q`, `ε` and the number `d` of the waves of `s`. The number `F₀` depends on the frequencies, on the energy and the interactions of the matter, and on `q` and `ε`. -/
theorem strong_worlds [FiniteDimensional ℂ Q] [Nontrivial Q] {h : Q →L[ℂ] Q} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} (lone : Lone h P) (g : κ → Q →L[ℂ] Q) (out : o ∉ s) (two : f o = 2) (pos : ∀ k ∈ s, 0 < f k) (s0 : s.Nonempty) {ε q : ℝ} (e0 : 0 < ε) (e1 : ε < 1) (q1 : 1 ≤ q) {K : ℕ} (K0 : K ≠ 0) :
    ∃ F₀ : ℝ, 0 < F₀ ∧ ∀ (N : κ → ℕ) (F : ℝ), F₀ ≤ F → (∀ k ∈ s, F ≤ f k * N k ∧ f k * N k ≤ q * F) →
      ∃ (e : ℝ) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (M : ℕ) (Ψ : Field κ Q), |e| ≤ 1 ∧ Bright f s (later e P) g N (low q s.card ε) (part q s.card ε) (1 - ε) U (world floor o M K Ψ) := by
  classical
  have d0 : s.card ≠ 0 := Finset.card_ne_zero.mpr s0
  have L1 := log_large d0 e0 e1
  set L := Real.log (8 * s.card / ε) with hL
  set x := part q s.card ε with hx
  have x0 : 0 < x := part_pos (by linarith) d0 e0 e1
  set C := 2 * ∑ k ∈ s, ‖g k‖ with hC
  have C0 : 0 ≤ C := by positivity
  have p0 : 0 < 1 - ε := by linarith
  have S0 : 0 ≤ ∑ k ∈ s, 8 / ε * L * (s.card * f k) := Finset.sum_nonneg fun k hk => by have := pos k hk; positivity
  have part1 : 0 ≤ 8 / ε * L * C := by positivity
  have part2 : 0 ≤ (C / (1 - ε) + ‖h‖ + 1) / x := by positivity
  refine ⟨8 / ε * L * C + ∑ k ∈ s, 8 / ε * L * (s.card * f k) + (C / (1 - ε) + ‖h‖ + 1) / x + 1, by linarith, fun N F big units => ?_⟩
  have F0 : 0 < F := by linarith
  obtain ⟨cont, group⟩ := lone.good
  obtain ⟨U', hU', -⟩ := Lawstands.true_law (f := f) cont g N s
  obtain ⟨E, Ψ, one, rest, strong, many, empty⟩ := all_strong pos s0 cont group hU' e0 e1 q1 F0 units (by linarith) fun k hk => by
    linarith [Finset.single_le_sum (f := fun k => 8 / ε * L * (s.card * f k)) (fun k hk => by have := pos k hk; positivity) hk]
  -- the energy is not below zero
  have E0 : 0 ≤ E := by
    obtain ⟨k, hk⟩ := s0
    have bound : ‖glow g N s Ψ‖ ≤ C := (glow_le g N s Ψ).trans_eq (by rw [one, mul_one])
    have A2 : 1 - ε < chance ({n | ∀ k ∈ s, x * N k ≤ n k ∧ n k ≤ N k} ∩ {n | ∀ i, i ∉ s → n i = 0}) Ψ := by
      refine many.trans_le (le_of_eq ?_)
      rw [chance_part, chance_part]
      congr 2
      refine same fun n => ?_
      rw [weigh_at, weigh_at]
      by_cases z : Ψ n = 0
      · rw [z, smul_zero, smul_zero]
      · congr 1
        have := empty n z
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
        exact if_congr ⟨fun a => ⟨a, this⟩, fun a => a.1⟩ rfl rfl
    refine energy_above hU' (Twobodies.law_back lone) rest (Y := x * F) bound (fun n hn => ?_) p0 (by linarith) A2 ?_
    · have fk := pos k hk
      have all : 0 ≤ energy f (n.erase k) := Finset.sum_nonneg fun i hi => by
        by_cases his : i ∈ s
        · have := pos i his
          positivity
        · have ii := Finsupp.mem_support_iff.mp hi
          rw [Finsupp.support_erase, Finset.mem_erase] at hi
          rw [Finsupp.erase_ne hi.1] at ii
          exact absurd (hn.2 i his) ii
      have sum : energy f n = energy f (n.erase k) + n k * f k := by
        conv_lhs => rw [← Finsupp.erase_add_single k n]
        rw [Waveclocks.energy_add, Waveclocks.energy_one]
      have a1 := mul_le_mul_of_nonneg_right (hn.1 k hk).1 fk.le
      have a2 := mul_le_mul_of_nonneg_left (units k hk).1 x0.le
      rw [sum]
      linarith
    · have : (C / (1 - ε) + ‖h‖ + 1) / x ≤ F := by linarith
      rw [div_le_iff₀ x0] at this
      have k2 : C / (1 - ε) < x * F - ‖h‖ := by linarith
      rw [div_lt_iff₀ p0] at k2
      linarith
  obtain ⟨M, hM⟩ := Nothingtuned.even_near E0
  set g' : κ → Q →L[ℂ] Q := fun k => if k ∈ s then g k else 0 with hg'
  have same1 : glow g N s = glow g' N s := glow_same (fun k hk => by rw [hg']; exact (if_pos hk).symm) N
  have same2 : glow (does g) N s = glow (does g') N s := glow_same (fun k hk => by rw [does, does, hg']; simp only [if_pos hk]) N
  obtain ⟨U'', hU'', -⟩ := Lawstands.true_law (f := f) (later_cont cont (2 * M - E)) g N s
  have rest'' := Nothingtuned.adds (e := 2 * M - E) (P' := later (2 * M - E) P) (fun t q => rfl) hU' hU'' rest
  obtain ⟨U, hU, -⟩ := Lawstands.true_law (f := f) (R := sizes (later (2 * M - E) P)) (Lawstands.field_cont (f := fun _ => -2) (later_cont cont _)) (does g) N s
  have ne : ∀ k ∈ s, k ≠ o := fun k hk z => out (z ▸ hk)
  refine ⟨2 * M - E, U, M, Ψ, hM, hU, (world_norm (floors (fun _ => LinearIsometryEquiv.refl ℂ Q) 0) M K0 Ψ).trans one, fun t => ?_, fun k hk => ?_, ?_⟩
  · have h1 := hU
    have h2 := hU''
    rw [same2] at h1
    rw [same1] at h2
    have w := world_rests (floors (later (2 * M - E) P) 0) two (show g' o = 0 from if_neg out) (fun j m q => floor_does (g' j) m q) (floor_back g') h2 h1 rest'' M K t
    rw [w, show (2 * (M : ℝ) - (E + (2 * M - E))) * t = 0 by ring, show turn 0 = 1 by simp [turn], one_smul]
  · rw [world_mean M K0 (ne k hk)]
    exact strong k hk
  · rw [world_chance M K0]
    · exact many
    · intro n i
      simp only [Set.mem_setOf_eq]
      refine forall₂_congr fun k hk => ?_
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne k hk), add_zero]

end world_

#print axioms mark_small
#print axioms chance_part
#print axioms energy_above
#print axioms world_mean
#print axioms world_chance
#print axioms glow_same
#print axioms strong_worlds
end Manyworld
