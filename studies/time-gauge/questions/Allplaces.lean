import Everyplace
import Regions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Completion

/- The product of infinitely many places exists, whatever the states of a single place are. This is von Neumann's construction for one given state at each place. The products of the states of the places fix all products of sums. What has to be shown is that no sum gets a negative square. -/
namespace Allplaces
open Everyplace UniformSpace
open scoped InnerProductSpace ComplexConjugate

universe u v

variable {X : Type u} {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- **No negative squares.** Schur's theorem for products over finitely many places. -/
theorem positive [DecidableEq X] {S : Type*} [Fintype S] (F : Finset X) (f : S → X → K) : ∀ c : S → ℂ, 0 ≤ (∑ i, ∑ j, conj (c i) * c j * ∏ x ∈ F, ⟪f i x, f j x⟫_ℂ).re := by
  induction F using Finset.induction_on with
  | empty =>
    intro c
    simp only [Finset.prod_empty, mul_one]
    rw [← Finset.sum_mul_sum, ← map_sum, Complex.conj_mul']
    rw [← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_nonneg _
  | insert x F hx ih =>
    intro c
    let W : Submodule ℂ K := Submodule.span ℂ (Set.range fun i => f i x)
    haveI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    let v : S → W := fun i => ⟨f i x, Submodule.subset_span ⟨i, rfl⟩⟩
    let b := stdOrthonormalBasis ℂ W
    have e : ∀ i j, ⟪f i x, f j x⟫_ℂ = ∑ k, conj ⟪(b k : W), v i⟫_ℂ * ⟪(b k : W), v j⟫_ℂ := fun i j => by
      rw [show ⟪f i x, f j x⟫_ℂ = ⟪v i, v j⟫_ℂ from rfl, ← b.sum_inner_mul_inner]
      exact Finset.sum_congr rfl fun k _ => by rw [inner_conj_symm]
    have q : ∑ i, ∑ j, conj (c i) * c j * ∏ y ∈ insert x F, ⟪f i y, f j y⟫_ℂ = ∑ k, ∑ i, ∑ j, conj (c i * ⟪(b k : W), v i⟫_ℂ) * (c j * ⟪(b k : W), v j⟫_ℂ) * ∏ y ∈ F, ⟪f i y, f j y⟫_ℂ := by
      rw [Finset.sum_comm]
      simp only [Finset.prod_insert hx, e]
      rw [Finset.sum_comm]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin _)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
    rw [q, Complex.re_sum]
    exact Finset.sum_nonneg fun k _ => ih _

section complete
variable (E : Type u) [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The product of two states, from lengths alone. -/
noncomputable def P (x y : Completion E) : ℂ := ((‖x + y‖ : ℂ) ^ 2 - (‖x - y‖ : ℂ) ^ 2 + ((‖x - Complex.I • y‖ : ℂ) ^ 2 - (‖x + Complex.I • y‖ : ℂ) ^ 2) * Complex.I) / 4

theorem P_cont {Y : Type*} [TopologicalSpace Y] {f g : Y → Completion E} (hf : Continuous f) (hg : Continuous g) : Continuous fun y => P E (f y) (g y) := by
  unfold P
  have h (z : ℂ) : Continuous fun y => z • g y := hg.const_smul z
  have n {u : Y → Completion E} (hu : Continuous u) : Continuous fun y => (‖u y‖ : ℂ) ^ 2 := (Complex.continuous_ofReal.comp hu.norm).pow 2
  exact (((n (hf.add hg)).sub (n (hf.sub hg))).add (((n (hf.sub (h _))).sub (n (hf.add (h _)))).mul continuous_const)).div_const 4

theorem P_on (x y : E) : P E x y = ⟪x, y⟫_ℂ := by
  unfold P
  rw [← Completion.coe_smul, ← Completion.coe_add, ← Completion.coe_add, ← Completion.coe_sub, ← Completion.coe_sub, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe, inner_eq_sum_norm_sq_div_four]
  rfl

/-- The product on the completed space. -/
noncomputable def space : InnerProductSpace ℂ (Completion E) :=
  { (inferInstance : NormedSpace ℂ (Completion E)) with
    inner := P E
    norm_sq_eq_re_inner := fun x => Completion.induction_on x (isClosed_eq (continuous_norm.pow 2) (Complex.continuous_re.comp (P_cont E continuous_id continuous_id))) fun a => by
      show ‖(a : Completion E)‖ ^ 2 = (P E a a).re
      rw [P_on, Completion.norm_coe]; exact norm_sq_eq_re_inner (𝕜 := ℂ) a
    conj_inner_symm := fun x y => Completion.induction_on₂ x y (isClosed_eq (Complex.continuous_conj.comp (P_cont E continuous_snd continuous_fst)) (P_cont E continuous_fst continuous_snd)) fun a b => by
      show conj (P E b a) = P E a b
      rw [P_on, P_on, inner_conj_symm]
    add_left := fun x y z => Completion.induction_on₃ x y z (isClosed_eq (P_cont E (continuous_fst.add (continuous_fst.comp continuous_snd)) (continuous_snd.comp continuous_snd)) ((P_cont E continuous_fst (continuous_snd.comp continuous_snd)).add (P_cont E (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)))) fun a b c => by
      show P E (a + b) c = P E a c + P E b c
      rw [← Completion.coe_add, P_on, P_on, P_on, inner_add_left]
    smul_left := fun x y r => Completion.induction_on₂ x y (isClosed_eq (P_cont E (continuous_fst.const_smul r) continuous_snd) (continuous_const.mul (P_cont E continuous_fst continuous_snd))) fun a b => by
      show P E (r • (a : Completion E)) b = conj r * P E a b
      rw [← Completion.coe_smul, P_on, P_on, inner_smul_left] }

/-- Every space of states can be made complete. -/
theorem complete : ∃ (J : Type u) (_ : NormedAddCommGroup J) (_ : InnerProductSpace ℂ J) (_ : CompleteSpace J) (i : E →ₗ[ℂ] J), (∀ x y, ⟪i x, i y⟫_ℂ = ⟪x, y⟫_ℂ) ∧ DenseRange i :=
  ⟨Completion E, inferInstance, space E, inferInstance, (Completion.toComplₗᵢ (𝕜 := ℂ) (E := E)).toLinearMap, P_on E, Completion.denseRange_coe⟩

end complete

/-- **States with given products.** Let `k f g` be the product that the states `f` and `g` ought to have. If no sum gets a negative square, there is a space of states with these products. -/
theorem exists_space {Q : Type u} (k : Q → Q → ℂ) (sym : ∀ f g, conj (k g f) = k f g) (pos : ∀ c : Q →₀ ℂ, 0 ≤ (∑ f ∈ c.support, ∑ g ∈ c.support, conj (c f) * c g * k f g).re) :
    ∃ (J : Type u) (_ : NormedAddCommGroup J) (_ : InnerProductSpace ℂ J) (_ : CompleteSpace J) (σ : Q → J), (∀ f g, ⟪σ f, σ g⟫_ℂ = k f g) ∧ Dense (Submodule.span ℂ (Set.range σ) : Set J) := by
  let B : (Q →₀ ℂ) → (Q →₀ ℂ) → ℂ := fun a b => a.sum fun f x => b.sum fun g y => conj x * y * k f g
  let core : PreInnerProductSpace.Core ℂ (Q →₀ ℂ) :=
    { inner := B
      conj_inner_symm := fun a b => by
        show conj (B b a) = B a b
        simp only [B, Finsupp.sum, map_sum, map_mul, Complex.conj_conj, sym]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by ring
      re_inner_nonneg := fun a => pos a
      add_left := fun a b c => by
        show B (a + b) c = B a c + B b c
        refine Finsupp.sum_add_index' (fun f => ?_) fun f x y => ?_
        · simp [Finsupp.sum]
        · simp only [Finsupp.sum, map_add, add_mul, Finset.sum_add_distrib]
      smul_left := fun a b r => by
        show B (r • a) b = conj r * B a b
        simp only [B]
        rw [Finsupp.sum_smul_index' fun f => by simp [Finsupp.sum]]
        simp only [Finsupp.sum, Finset.mul_sum, smul_eq_mul, map_mul]
        exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by ring }
  letI N : SeminormedAddCommGroup (Q →₀ ℂ) := @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ _ _ _ _ core
  letI I : InnerProductSpace ℂ (Q →₀ ℂ) :=
    { @InnerProductSpace.Core.toNormedSpace ℂ _ _ _ _ core, core with
      norm_sq_eq_re_inner := fun x => by
        show √((B x x).re) ^ 2 = (B x x).re
        exact Real.sq_sqrt (pos x) }
  obtain ⟨J, j1, j2, j3, i, hi, d⟩ := complete (Q →₀ ℂ)
  refine ⟨J, j1, j2, j3, fun f => i (Finsupp.single f 1), fun f g => ?_, ?_⟩
  · rw [hi]
    show B _ _ = _
    simp [B]
  · have : (Submodule.span ℂ (Set.range fun f => i (Finsupp.single f 1)) : Set J) = Set.range i := by
      have e : (Finsupp.linearCombination ℂ fun f => i (Finsupp.single f 1)) = i := by
        ext f; simp
      rw [← Finsupp.range_linearCombination, e]; rfl
    rw [this]; exact d

/-- **The product of infinitely many places exists**, for any states of the single places and for any given states `e x` of length one. -/
theorem exists_product [DecidableEq X] {e : X → K} (e1 : ∀ x, ‖e x‖ = 1) : ∃ (J : Type (max u v)) (_ : NormedAddCommGroup J) (_ : InnerProductSpace ℂ J) (_ : CompleteSpace J) (τ : Fam e → J), Product e τ := by
  have on : ∀ (F : Finset X) (f g : Fam e), (∀ x, x ∉ F → f.1 x = e x) → (∀ x, x ∉ F → g.1 x = e x) → ∏ᶠ x, ⟪f.1 x, g.1 x⟫_ℂ = ∏ x ∈ F, ⟪f.1 x, g.1 x⟫_ℂ := fun F f g hf hg =>
    finprod_eq_prod_of_mulSupport_subset _ fun x hx => by
      by_contra q
      exact hx (by show ⟪f.1 x, g.1 x⟫_ℂ = 1; rw [hf x q, hg x q, inner_self_eq_norm_sq_to_K, e1]; simp)
  obtain ⟨J, j1, j2, j3, τ, h, d⟩ := exists_space (Q := Fam e) (fun f g => ∏ᶠ x, ⟪f.1 x, g.1 x⟫_ℂ) (fun f g => by
    obtain ⟨F, hf, hg⟩ := two f g
    show conj (∏ᶠ x, ⟪g.1 x, f.1 x⟫_ℂ) = ∏ᶠ x, ⟪f.1 x, g.1 x⟫_ℂ
    rw [on F g f hg hf, on F f g hf hg, map_prod]
    exact Finset.prod_congr rfl fun x _ => inner_conj_symm _ _) fun c => by
    choose F hF using fun f : Fam e => f.2
    let G : Finset X := c.support.biUnion F
    have off : ∀ f ∈ c.support, ∀ x, x ∉ G → f.1 x = e x := fun f hf x hx => hF f x fun q => hx (Finset.mem_biUnion.mpr ⟨f, hf, q⟩)
    have := positive G (fun f : c.support => f.1.1) fun f => c f
    rw [← Finset.sum_coe_sort]
    simp only [← Finset.sum_coe_sort c.support]
    refine this.trans_eq (congrArg Complex.re (Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_))
    exact congrArg (conj (c f) * c g * ·) (on G _ _ (off _ f.2) (off _ g.2)).symm
  exact ⟨J, j1, j2, j3, τ, e1, fun F f g hf hg => (h f g).trans (on F f g hf hg), d⟩

/-- **Infinitely many constraints, and time at every place.** Let there be any set of places, finite or infinite, that do not act on each other. At each place let there be states on which the energy is as small as one likes, and one state that never comes back. Then there is a space of states of the universe in which one state obeys the constraints of all places, and in every such state almost all questions tell time and law for ever. -/
theorem emerges {X : Type u} [DecidableEq X] {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {V : X → ℝ → K →ₗᵢ[ℂ] K} (w : ∀ x, Separated.Runs (V x)) :
    ∃ (e : X → K) (J : Type (max u v)) (_ : NormedAddCommGroup J) (_ : InnerProductSpace ℂ J) (_ : CompleteSpace J) (τ : Fam e → J), Ready V e ∧ Product e τ ∧ ∀ (G : Type) [Group G] [MulAction G X], (∀ (g : G) x, V (g • x) = V x) → Everywhen τ V G := by
  obtain ⟨e, r, es⟩ := exists_ready w
  obtain ⟨J, j1, j2, j3, τ, t⟩ := exists_product r.unit
  exact ⟨e, J, j1, j2, j3, τ, r, t, fun G _ _ same => Everyplace.emerges t w r same fun g x => es _ _ (same g x)⟩

section filled
open Observed Contents Particles Laden Fermions Kasner Drift Hubble Rescale Massive Regions

/-- One region with everything in `Particles.emerges`: any finite number of places `Q` that act on each other, a positive cosmological constant, curved space, matter, radiation, heavy fields that act on each other, and fermions. -/
theorem region {Q K S : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S] [Nonempty S] (a : K → Q) (b : K → Option (Fin 3))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {j : Many S ((Q × Fin 5) ⊕ K) →ₗᵢ[ℂ] H}
    {Λ : ℝ} (lam : 0 < Λ) {W : Q → (Fin 2 → ℝ) → ℝ} (sW : ∀ q, ContDiff ℝ 2 (W q)) (w : Q → Q → ℝ) {M : Q → ℝ → ℝ} (sM : ∀ q, ContDiff ℝ 2 (M q)) {R : Q → ℝ → ℝ} (cR : ∀ q, Continuous (R q))
    {m : K → ℝ} (heavy : ∀ k, (if b k = none then 3 / 4 else 1 / 12) * Λ < m k ^ 2) {U : Q → ℝ → (Q × Fin 5 → ℝ) → (K → ℝ) → ℝ} (cU : ∀ q, Continuous fun y : ℝ × (Q × Fin 5 → ℝ) × (K → ℝ) => U q y.1 y.2.1 y.2.2) {c' c : Q → ℝ → (Q × Fin 5 → ℝ) → ℝ} (cc' : ∀ q, Continuous fun y : ℝ × (Q × Fin 5 → ℝ) => c' q y.1 y.2)
    (thin' : ∀ q ε o φ, 0 < ε → (∀ k, |φ k| ≤ 1) → |U q ε o φ| ≤ c' q ε o * ∑ k, (|φ k| ^ 3 + ε * |φ k| ^ 2 + ε ^ 2 * |φ k|))
    (E : S → ℝ) {z : Q → S → S → ℝ → (Q × Fin 5 → ℝ) → (K → ℝ) → ℂ} (cz : ∀ q s r, Continuous fun y : ℝ × (Q × Fin 5 → ℝ) × (K → ℝ) => z q s r y.1 y.2.1 y.2.2) (herm : ∀ q s r ε o φ, conj (z q s r ε o φ) = z q r s ε o φ) (cc : ∀ q, Continuous fun y : ℝ × (Q × Fin 5 → ℝ) => c q y.1 y.2)
    (thin : ∀ q s r ε o φ, 0 < ε → (∀ k, |φ k| ≤ 1) → ‖z q s r ε o φ‖ ≤ c q ε o * (ε + ∑ k, |φ k|))
    {V : ℝ → H →ₗᵢ[ℂ] H} (e : Fermions.Energy j (rest a b Λ W w M R m U) (matrix a b E z) V) : Separated.Runs V := by
  refine Regions.runs (Observed.whole lam sW w sM cR) (by norm_num : (-1 : ℝ) < 0) (light_thins cR) _ (fun k => ?_) (acts_cont a b cU) (Contents.weak a b cc' thin') E (does_cont a b cz) (fun s r y => ?_) (Particles.weak a b cc thin) e
  · refine lt_of_eq_of_lt ?_ (heavy k)
    rw [part_up]
    rcases b k with _ | i
    · rw [mark_none, if_pos rfl]; ring
    · rw [mark_some, if_neg (by simp)]; ring
  · unfold does
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => herm q s r _ _ _

end filled

#print axioms positive
#print axioms complete
#print axioms exists_space
#print axioms exists_product
#print axioms emerges
#print axioms region
end Allplaces
