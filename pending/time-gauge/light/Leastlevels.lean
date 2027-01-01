import Manylevels

/- **Light that leaves no state within finitely many levels alone.** The body has infinitely many levels. `Wakes` is the condition of `Anylight.Wakes` for the states within finitely many levels `F`: if such a state is a state of one energy, and light of one frequency turns it only into multiples of itself, in both directions, then this light has no force on the body. Then there are finitely many levels `F'` and a number `c > 0` such that the energy and the light together do at least `c` times the size of the force to every state within `F`, and this can be seen within the levels `F'` alone (`floor`). The levels `F'` and the number `c` do not depend on the state or on the light. -/
namespace Leastlevels
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Friedmann (step step_at)
open Standstill Samepitch Pushed Everystate Anylight Manylevels

variable {κ ι : Type*} {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {u : ι → Q} {e : ι → ℝ} {f : κ → ℝ} {s : Finset κ}

/-- **Light of the frequency `v` that has a force on the body leaves no state within the levels `F` alone.** Take any state `q` within the levels `F` and any light with this frequency, with the amplitudes `z k`. If `q` is a state of one energy, and the common force of this light, in both directions, turns `q` only into multiples of `q`, then this light has no force on the body at all. -/
def Wakes (u : ι → Q) (e : ι → ℝ) (a : κ → Q →L[ℂ] Q) (s : Finset κ) (f : κ → ℝ) (v : ℝ) (F : Finset ι) : Prop :=
  ∀ q : Q, ‖q‖ = 1 → within u F q = q → ∀ z : κ → ℂ, (∃ c : ℂ, energy u e F q = c • q) → (∃ c : ℂ, force a s f v z q = c • q) → (∃ c : ℂ, adjoint (force a s f v z) q = c • q) → force a s f v z = 0

/-- **What the energy does to the state `q`, and what the light and the reversed light do to it as far as the levels `F'` show it.** -/
noncomputable def strike (u : ι → Q) (F' : Finset ι) (h A : Q →L[ℂ] Q) (q : Q) : ℝ := ‖pushed h q‖ + (‖within u F' (pushed A q)‖ + ‖within u F' (pushed (adjoint A) q)‖)

theorem strike_nonneg (F' : Finset ι) (h A : Q →L[ℂ] Q) (q : Q) : 0 ≤ strike u F' h A q := by unfold strike; positivity

/-- More levels show more. -/
theorem strike_mono (hu : Orthonormal ℂ u) {F' F'' : Finset ι} (sub : F' ⊆ F'') (h A : Q →L[ℂ] Q) (q : Q) : strike u F' h A q ≤ strike u F'' h A q := by
  unfold strike
  linarith [within_mono hu sub (pushed A q), within_mono hu sub (pushed (adjoint A) q)]

/-- Weaker light does less, but the energy does the same. -/
theorem strike_scale (F' : Finset ι) (h A : Q →L[ℂ] Q) (q : Q) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) : r * strike u F' h A q ≤ strike u F' h ((r : ℂ) • A) q := by
  have e : adjoint ((r : ℂ) • A) = (r : ℂ) • adjoint A := by rw [map_smulₛₗ, Complex.conj_ofReal]
  rw [strike, strike, e, pushed_smul, pushed_smul, map_smul, map_smul, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg r0]
  have := mul_le_of_le_one_left (norm_nonneg (pushed h q)) r1
  linarith

/-- Stronger light does more. -/
theorem strike_grow (F' : Finset ι) (h A : Q →L[ℂ] Q) (q : Q) {r : ℝ} (r1 : 1 ≤ r) : strike u F' h A q ≤ strike u F' h ((r : ℂ) • A) q := by
  have r0 : 0 ≤ r := zero_le_one.trans r1
  have e : adjoint ((r : ℂ) • A) = (r : ℂ) • adjoint A := by rw [map_smulₛₗ, Complex.conj_ofReal]
  rw [strike, strike, e, pushed_smul, pushed_smul, map_smul, map_smul, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg r0]
  have := le_mul_of_one_le_left (norm_nonneg (within u F' (pushed A q))) r1
  have := le_mul_of_one_le_left (norm_nonneg (within u F' (pushed (adjoint A) q))) r1
  linarith

omit [CompleteSpace Q] in
/-- The states of length one within finitely many levels are a compact set. -/
theorem compact_within (hu : Orthonormal ℂ u) (F : Finset ι) : IsCompact {q : Q | ‖q‖ = 1 ∧ within u F q = q} := by
  let φ : (F → ℂ) → Q := fun c => ∑ n : F, c n • u n
  have cφ : Continuous φ := continuous_finset_sum _ fun n _ => (continuous_apply n).smul continuous_const
  have big : IsCompact (φ '' Metric.closedBall 0 1) := (isCompact_closedBall _ _).image cφ
  have closed : IsClosed {q : Q | ‖q‖ = 1 ∧ within u F q = q} := (isClosed_eq continuous_norm continuous_const).inter (isClosed_eq (within u F).continuous continuous_id)
  refine big.of_isClosed_subset closed fun q hq => ⟨fun n => ⟪u n, q⟫_ℂ, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun n => (inner_level_le hu n q).trans_eq hq.1
  · show ∑ n : F, ⟪u n, q⟫_ℂ • u n = q
    rw [Finset.sum_coe_sort F fun n => ⟪u n, q⟫_ℂ • u n, ← within_at]
    exact hq.2

/-- **There is a least amount, and finitely many levels show it.** The levels are a basis. If light of this frequency that has a force leaves no state within the levels `F` alone (`Wakes`), then there are finitely many levels `F'` and a number `c > 0` with the following property. For every state `q` within `F` and all light of this frequency, the energy and the light together do at least `c` times the size of the force to `q`, counted within the levels `F'` only. -/
theorem floor (hu : Orthonormal ℂ u) (total : ∀ x : Q, (∀ n, ⟪u n, x⟫_ℂ = 0) → x = 0) {a : κ → Q →L[ℂ] Q} {v : ℝ} {F : Finset ι} (wakes : Wakes u e a s f v F) :
    ∃ F' : Finset ι, F ⊆ F' ∧ ∃ c : ℝ, 0 < c ∧ ∀ q : Q, ‖q‖ = 1 → within u F q = q → ∀ z : κ → ℂ, (∀ k, ‖z k‖ ≤ 1) → c * ‖force a s f v z‖ ≤ strike u F' (energy u e F) (force a s f v z) q := by
  classical
  set C := s.filter fun k => f k = v with hC
  set h := energy u e F with hh
  let P := LinearMap.range (forces a C)
  have := FiniteDimensional.proper ℂ P
  let K : Set (Q × P) := {q : Q | ‖q‖ = 1 ∧ within u F q = q} ×ˢ Metric.sphere 0 1
  have compact : IsCompact K := (compact_within hu F).prod (isCompact_sphere _ _)
  have c : Continuous fun p : Q × P => (p.2 : Q →L[ℂ] Q) := continuous_subtype_val.comp continuous_snd
  have push : ∀ F : Q × P → Q →L[ℂ] Q, Continuous F → Continuous fun p => pushed (F p) p.1 := fun F hF => by
    have d : Continuous fun p : Q × P => F p p.1 := hF.clm_apply continuous_fst
    exact d.sub ((continuous_fst.inner d).smul continuous_fst)
  have contH : Continuous fun p : Q × P => hit h (p.2 : Q →L[ℂ] Q) p.1 :=
    (push (fun _ => h) continuous_const).norm.add ((push _ c).norm.add (push _ ((adjoint (𝕜 := ℂ) (E := Q) (F := Q)).continuous.comp c)).norm)
  have contS : ∀ F' : Finset ι, Continuous fun p : Q × P => strike u F' h (p.2 : Q →L[ℂ] Q) p.1 := fun F' =>
    (push (fun _ => h) continuous_const).norm.add ((((within u F').continuous.comp (push _ c)).norm).add (((within u F').continuous.comp (push _ ((adjoint (𝕜 := ℂ) (E := Q) (F := Q)).continuous.comp c))).norm))
  have fl : ∃ F' : Finset ι, F ⊆ F' ∧ ∃ c : ℝ, 0 < c ∧ ∀ p ∈ K, c ≤ strike u F' h (p.2 : Q →L[ℂ] Q) p.1 := by
    by_cases ne : K.Nonempty
    · obtain ⟨p, hp, min⟩ := compact.exists_isMinOn ne contH.continuousOn
      have pos : 0 < hit h (p.2 : Q →L[ℂ] Q) p.1 := lt_of_le_of_ne (hit_nonneg _ _ _) fun e => by
        have one : ‖p.1‖ = 1 := hp.1.1
        have two : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
        rw [hit] at e
        have n1 := norm_nonneg (pushed h p.1)
        have n2 := norm_nonneg (pushed (p.2 : Q →L[ℂ] Q) p.1)
        have n3 := norm_nonneg (pushed (adjoint (p.2 : Q →L[ℂ] Q)) p.1)
        obtain ⟨x, hx⟩ := p.2.2
        let z : κ → ℂ := fun k => if hk : k ∈ C then x ⟨k, hk⟩ else 0
        have hz : (fun k : C => z k) = x := funext fun k => by simp [z]
        have F : force a s f v z = (p.2 : Q →L[ℂ] Q) := by rw [← among_force, hz]; exact hx
        have none := wakes p.1 one hp.1.2 z ((pushed_zero one).mp (norm_eq_zero.mp (by linarith))) (by rw [F]; exact (pushed_zero one).mp (norm_eq_zero.mp (by linarith))) (by rw [F]; exact (pushed_zero one).mp (norm_eq_zero.mp (by linarith)))
        rw [F] at none
        have : ‖p.2‖ = 0 := (congrArg norm none).trans norm_zero
        rw [this] at two
        exact zero_ne_one two
      set c₀ := hit h (p.2 : Q →L[ℂ] Q) p.1 with hc₀
      have cover : K ⊆ ⋃ F' : Finset ι, {p' : Q × P | c₀ / 2 < strike u F' h (p'.2 : Q →L[ℂ] Q) p'.1} := fun p' hp' => by
        have big : c₀ ≤ hit h (p'.2 : Q →L[ℂ] Q) p'.1 := min hp'
        obtain ⟨F₁, h1⟩ := fills hu total (pushed (p'.2 : Q →L[ℂ] Q) p'.1) (ε := c₀ / 4) (by positivity)
        obtain ⟨F₂, h2⟩ := fills hu total (pushed (adjoint (p'.2 : Q →L[ℂ] Q)) p'.1) (ε := c₀ / 4) (by positivity)
        refine Set.mem_iUnion.mpr ⟨F₁ ∪ F₂, ?_⟩
        have a1 := h1 (F₁ ∪ F₂) Finset.subset_union_left
        have a2 := h2 (F₁ ∪ F₂) Finset.subset_union_right
        have b1 := norm_sub_norm_le (pushed (p'.2 : Q →L[ℂ] Q) p'.1) (within u (F₁ ∪ F₂) (pushed (p'.2 : Q →L[ℂ] Q) p'.1))
        have b2 := norm_sub_norm_le (pushed (adjoint (p'.2 : Q →L[ℂ] Q)) p'.1) (within u (F₁ ∪ F₂) (pushed (adjoint (p'.2 : Q →L[ℂ] Q)) p'.1))
        show c₀ / 2 < strike u (F₁ ∪ F₂) h (p'.2 : Q →L[ℂ] Q) p'.1
        rw [hit] at big
        rw [strike]
        linarith
      obtain ⟨F', hF'⟩ := compact.elim_directed_cover (fun F' : Finset ι => {p' : Q × P | c₀ / 2 < strike u F' h (p'.2 : Q →L[ℂ] Q) p'.1}) (fun F' => isOpen_lt continuous_const (contS F')) cover fun F₁ F₂ =>
        ⟨F₁ ∪ F₂, fun p' (hp' : c₀ / 2 < _) => lt_of_lt_of_le hp' (strike_mono hu Finset.subset_union_left _ _ _), fun p' (hp' : c₀ / 2 < _) => lt_of_lt_of_le hp' (strike_mono hu Finset.subset_union_right _ _ _)⟩
      exact ⟨F' ∪ F, Finset.subset_union_right, c₀ / 2, by positivity, fun p' hp' => (le_of_lt (hF' hp')).trans (strike_mono hu Finset.subset_union_left _ _ _)⟩
    · exact ⟨F, subset_rfl, 1, one_pos, fun p hp => absurd ⟨p, hp⟩ ne⟩
  obtain ⟨F', sub, c, c0, floor⟩ := fl
  set G := ∑ k ∈ s, ‖a k‖ + 1 with hG
  have G1 : 1 ≤ G := by have := Finset.sum_nonneg fun k (_ : k ∈ s) => norm_nonneg (a k); linarith
  refine ⟨F', sub, c / G, div_pos c0 (by linarith), fun q one hq z z1 => ?_⟩
  set A := force a s f v z with hA
  have FG : ‖A‖ ≤ G := (force_small a v z1).trans (by linarith)
  by_cases z0 : ‖A‖ = 0
  · rw [z0, mul_zero]
    exact strike_nonneg _ _ _ _
  have nC : (‖A‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z0
  have mem : A ∈ P := ⟨fun k => z k, among_force a v z⟩
  have m := floor (q, (‖A‖ : ℂ)⁻¹ • ⟨A, mem⟩) ⟨⟨one, hq⟩, mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm]; exact inv_mul_cancel₀ z0)⟩
  have back : (‖A‖ : ℂ) • ((‖A‖ : ℂ)⁻¹ • A) = A := by rw [smul_smul, mul_inv_cancel₀ nC, one_smul]
  have m' : c ≤ strike u F' h ((‖A‖ : ℂ)⁻¹ • A) q := m
  have div1 : c / G ≤ c := div_le_self c0.le G1
  rcases le_total ‖A‖ 1 with le | ge
  · have l := strike_scale (u := u) F' h ((‖A‖ : ℂ)⁻¹ • A) q (norm_nonneg A) le
    rw [back] at l
    refine le_trans ?_ l
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (div1.trans m') (norm_nonneg _)
  · have l := strike_grow (u := u) F' h ((‖A‖ : ℂ)⁻¹ • A) q ge
    rw [back] at l
    refine le_trans ?_ (m'.trans l)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left FG c0.le

#print axioms strike_nonneg
#print axioms strike_mono
#print axioms strike_scale
#print axioms strike_grow
#print axioms compact_within
#print axioms floor
end Leastlevels
