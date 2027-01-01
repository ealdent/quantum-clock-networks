import Fulllists
import Geomcount

/- **States that never change in which every wave has many quanta.** Matter with finitely many levels is in a box with finitely many waves. The interaction `H` of matter and light is any bounded one, and nothing is asked of the frequencies. They can be equal, or fit the matter. For every large energy `X` there is a state that never changes in which, with a chance as near to one as one likes, every wave has at least about `X / (m d)` and at most about `X log (m d)` of energy, all at once (`box_state`). Here `d` is the number of the waves. The proof compares the weight `exp (- energy / X)` of all states with and without the interaction (`Twolists`), and counts the patterns (`Geomcount`). It does not say which state it is. -/
namespace Allstrong
open scoped InnerProductSpace ComplexConjugate
open OneTime Inlight Stored Waveclocks Twolists Fulllists Geomcount MeasureTheory

/-- The chance to find one of finitely many patterns is a sum. -/
theorem chance_sum {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (t : Finset X) (v : Store X W) : chance (t : Set X) v = ∑ n ∈ t, ‖v n‖ ^ 2 := by
  have i : Integrable (fun x => ‖v x‖ ^ 2) (Measure.count : Measure X) := (Lp.memLp v).norm.integrable_sq
  rw [chance, integral_finset _ _ i.integrableOn]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Measure.real, Measure.count_singleton]
  simp

/-- One of the patterns in which each wave has enough quanta, and not too many. -/
def Among {κ : Type*} (s : Finset κ) (f : κ → ℝ) (X m : ℝ) : Set (κ →₀ ℕ) := {n | ∀ k ∈ s, ⌊X / (m * s.card * f k)⌋₊ ≤ n k ∧ n k ≤ ⌊X * Real.log (m * s.card) / f k⌋₊}

variable {κ : Type*} [Fintype κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {H : Field κ W →L[ℂ] Field κ W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W}

omit [Fintype κ] in
/-- Finitely many waves with positive frequencies are a box. -/
theorem is_box [Finite κ] (pos : ∀ k, 0 < f k) (E : ℝ) : {n : κ →₀ ℕ | energy f n ≤ E}.Finite := by
  classical
  have := Fintype.ofFinite κ
  refine (range (fun _ => 0) fun k => ⌊E / f k⌋₊).finite_toSet.subset fun n hn => ?_
  refine Finset.mem_coe.mpr (range_mem.mpr fun k => ⟨Nat.zero_le _, Nat.le_floor ((le_div_iff₀ (pos k)).mpr ?_)⟩)
  exact (Truecounts.energy_ge (fun k => (pos k).le) n k).trans hn

/-- **A state that never changes in which all waves have quanta.** There are `d` waves with any frequencies `f k > 0`. The matter has finitely many independent states and any law `R` of its own that is continuous in time and does the same at every time. The interaction `H` is any bounded one, with the bound `C`. Take an energy `X > C` and a number `m ≥ 2`, and any `ρ` below `(1 - 2 / m) (1 - C / X) ^ 2`. Then there is a state of length one that only turns, with one energy `E`, in which with a chance of more than `ρ` every wave has at least `⌊X / (m d f k)⌋` and at most `⌊X log (m d) / f k⌋` quanta, for all waves at once. -/
theorem box_state [Nontrivial W] (pos : ∀ k, 0 < f k) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (hU : Evolves (law f R) U fun _ => H) {C X m ρ : ℝ} (hC : ∀ v, ‖H v‖ ≤ C * ‖v‖) (X0 : 0 < X) (big : C < X) (m2 : 2 ≤ m) (ρ0 : 0 ≤ ρ) (hρ : ρ < (1 - 2 / m) * (1 - C / X) ^ 2) :
    ∃ (E : ℝ) (Φ : Field κ W), ‖Φ‖ = 1 ∧ (∀ t, U t Φ = turn (-E * t) • Φ) ∧ ρ < chance (Among Finset.univ f X m) Φ := by
  classical
  obtain ⟨w, c, hw⟩ := levels cont group
  obtain ⟨J, e, L, full, rest⟩ := exact cont group (is_box pos) hU
  have β0 : 0 < 1 / X := by positivity
  have hZ := all_at_most β0 pos c
  have A0 : 0 < ∑ i, Real.exp (-(1 / X) * c i) := by
    have : Nonempty (Fin (Module.finrank ℂ W)) := ⟨⟨0, Module.finrank_pos⟩⟩
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have w0 := whole_pos β0 pos
  set G := range (least f X m) (most f X m) with hG
  obtain ⟨j, hj⟩ := heavy (free_full w) full (hU.sym 0) hC (E := fun x => energy f x.1 + c x.2) (L := L) (fun x j => Inquanta.weighs hU (bare_turns hw x) (rest j)) β0.le (by rw [one_div_mul_eq_div, div_lt_one X0]; exact big) hZ (G ×ˢ Finset.univ) ρ0 (by
    rw [Geomcount.split, one_div_mul_eq_div]
    have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (share pos X0 m2) A0.le) (sq_nonneg (1 - C / X))
    refine lt_of_lt_of_le ?_ k
    have := mul_lt_mul_of_pos_right hρ (mul_pos w0 A0)
    linarith)
  refine ⟨L j, e j, full.ortho.1 j, rest j, hj.trans_le (le_of_eq ?_)⟩
  have set_eq : Among Finset.univ f X m = (G : Set (κ →₀ ℕ)) := Set.ext fun n => by
    simp only [Among, Set.mem_setOf_eq, Finset.mem_univ, true_implies, hG, Finset.mem_coe, range_mem, least, most, Finset.card_univ]
  rw [set_eq, chance_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [bare_inner]
  exact w.sum_sq_norm_inner_right _

#print axioms chance_sum
#print axioms is_box
#print axioms box_state
end Allstrong
