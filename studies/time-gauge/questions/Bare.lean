import Enough
import Untold
import Solely

/- The set of questions fixes the time. Does it also fix the law? It does if only numbers commute with what the questions do to the rest. If this is so for one question of a universe, it is so for almost every question. -/
namespace Bare
open Typical Boundless Enough Matrix Filter Topology Carried Lawful Bound
open scoped InnerProductSpace

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} {k : ℕ}

/-- The products of the "yes" states at the reading `0` with those at the reading `s`. -/
def products (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) (c : Fin k → D) (s : ℝ) : Matrix (Fin k) (Fin k) ℂ := of fun i j => ⟪ι (c i), V s (ι (c j))⟫_ℂ

/-- On a straight line all but finitely many are good, if one is. -/
theorem line {c₀ c₁ : Fin (k + 1) → D} {x₀ : ℝ} (g : Good 0 (products V ι fun i => c₀ i + (x₀ : ℂ) • (c₁ i - c₀ i))) : {x : ℝ | ¬Good 0 (products V ι fun i => c₀ i + (x : ℂ) • (c₁ i - c₀ i))}.Finite := by
  let e : Fin (k + 1) → D := fun i => c₁ i - c₀ i
  let P : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) (Polynomial ℂ) := fun s => of fun i j =>
    Polynomial.C ⟪ι (c₀ i), V s (ι (c₀ j))⟫_ℂ + Polynomial.X * Polynomial.C (⟪ι (c₀ i), V s (ι (e j))⟫_ℂ + ⟪ι (e i), V s (ι (c₀ j))⟫_ℂ) + Polynomial.X ^ 2 * Polynomial.C ⟪ι (e i), V s (ι (e j))⟫_ℂ
  have eP : ∀ x : ℝ, (fun s => (P s).map (Polynomial.evalRingHom (x : ℂ))) = products V ι fun i => c₀ i + (x : ℂ) • (c₁ i - c₀ i) := fun x => by
    funext s; ext i j
    show Polynomial.eval (x : ℂ) (P s i j) = ⟪ι (c₀ i + (x : ℂ) • e i), V s (ι (c₀ j + (x : ℂ) • e j))⟫_ℂ
    simp only [P, of_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; ring
  rw [← eP x₀] at g
  have := Enough.line g
  simpa only [eP] using this

/-- Two sums in a row are a product of matrices. -/
theorem nest {m : Type*} [Fintype m] (X Y : Matrix m m ℂ) (v : m → J) (j : m) : ∑ i, X i j • ∑ l, Y l i • v l = ∑ l, (Y * X) l j • v l := by
  simp only [Finset.smul_sum, smul_smul, mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]

variable (w : World V ι U H ψ)
include w

theorem asks (c : Fin k → D) : Asks (ask V ι c) := by
  let K := LinearMap.range (put ι c).toLinearMap
  have hE : ∀ t x, ask V ι c t x = V t (K.starProjection (V (-t) x)) := fun _ _ => rfl
  have back : ∀ t x, V (-t) (V t x) = x := fun t x => by rw [← w.add, neg_add_cancel, w.none]
  refine ⟨fun t x => ?_, fun t x y => ?_⟩
  · rw [hE t (ask V ι c t x), hE, back, Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
  · have sy : ∀ x y, ⟪K.starProjection x, y⟫_ℂ = ⟪x, K.starProjection y⟫_ℂ := fun x y => K.starProjection_isSymmetric x y
    rw [hE, hE, Untold.adj w, sy, Untold.adj w (-t), neg_neg]

theorem moves (c : Fin k → D) : Moves (ask V ι c) V := ⟨w.none, w.add, fun t s x => by
  have : V (-(s + t)) (V t x) = V (-s) x := by rw [← w.add, show -(s + t) + t = -s by ring]
  show V t (V s _) = V (s + t) ((LinearMap.range (put ι c).toLinearMap).starProjection (V (-(s + t)) (V t x)))
  rw [this, add_comm s t, w.add]; rfl⟩

/-- One question asked about a "yes" state of another. -/
theorem step {c : Fin k → D} (d : (products V ι c 0).det ≠ 0) (s t : ℝ) (j : Fin k) :
    ask V ι c s (V t (ι (c j))) = ∑ i, ((products V ι c 0).det⁻¹ * ((products V ι c 0).adjugate * products V ι c (t - s)) i j) • V s (ι (c i)) := by
  let K := LinearMap.range (put ι c).toLinearMap
  set G := products V ι c 0 with hG
  set A := products V ι c (t - s) with hA
  have mem : ∀ i, ι (c i) ∈ K := fun i => ⟨⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩
  have pr : K.starProjection (V (t - s) (ι (c j))) = ∑ i, (G.det⁻¹ * (G.adjugate * A) i j) • ι (c i) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem i)) ?_
    rintro _ ⟨x, rfl⟩
    -- It is enough to look at the products with the states `c l`.
    have le : Yes c ≤ LinearMap.ker (innerₛₗ ℂ (V (t - s) (ι (c j)) - ∑ i, (G.det⁻¹ * (G.adjugate * A) i j) • ι (c i)) ∘ₗ ι.toLinearMap) := Submodule.span_le.mpr (by
      rintro _ ⟨l, rfl⟩
      show ⟪V (t - s) (ι (c j)) - ∑ i, (G.det⁻¹ * (G.adjugate * A) i j) • ι (c i), ι (c l)⟫_ℂ = 0
      rw [← inner_conj_symm, inner_sub_right, inner_sum]
      have : ∑ i, ⟪ι (c l), (G.det⁻¹ * (G.adjugate * A) i j) • ι (c i)⟫_ℂ = (G * (G.det⁻¹ • (G.adjugate * A))) l j := by
        rw [mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_right, mul_comm, smul_apply, smul_eq_mul]
        congr 1
        show _ = ⟪ι (c l), V 0 (ι (c i))⟫_ℂ
        rw [w.none]
      rw [this, mul_smul_comm, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ d, one_smul]
      show starRingEnd ℂ (A l j - A l j) = 0
      rw [sub_self, map_zero])
    exact le x.2
  show V s (K.starProjection (V (-s) (V t (ι (c j))))) = _
  rw [← w.add, show -s + t = t - s by ring, pr, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

/-- **Only numbers commute with what the questions do to the rest.** -/
theorem whole {c : Fin (k + 1) → D} (d : (gram c).det ≠ 0) (g : Good 0 (products V ι c)) {P : ℝ → Yes c →ₗᵢ[ℂ] J} (P0 : ∀ u : Yes c, P 0 u = ι u) (T : Yes c →ₗ[ℂ] Yes c)
    (com : ∀ a, Seen (ask V ι c) P a → ∀ u, T (a u) = a (T u)) : ∃ z : ℂ, ∀ u, T u = z • u := by
  have eG : products V ι c 0 = gram c := by
    ext i j
    show ⟪ι (c i), V 0 (ι (c j))⟫_ℂ = ⟪c i, c j⟫_ℂ
    rw [w.none, ι.inner_map_map]
  have d' : (products V ι c 0).det ≠ 0 := by rwa [eG]
  let B : Module.Basis (Fin (k + 1)) ℂ (Yes c) := Module.Basis.span (independent d)
  have hB : ∀ j, ((B j : Yes c) : D) = c j := fun j => Module.Basis.span_apply (independent d) j
  let δ := (products V ι c 0).det⁻¹
  have δ0 : δ ≠ 0 := inv_ne_zero d'
  let M := LinearMap.toMatrix B B T
  have all : ∀ s t, M * done (products V ι c) s t = done (products V ι c) s t * M := fun s t => by
    let N := (δ * δ * δ) • done (products V ι c) s t
    let a : Yes c →ₗ[ℂ] Yes c := Matrix.toLin B B N
    have seen : Seen (ask V ι c) P a := by
      refine ⟨[s, t], fun u => ?_⟩
      have : ι.toLinearMap ∘ₗ (Yes c).subtype ∘ₗ a = ask V ι c 0 ∘ₗ ask V ι c s ∘ₗ ask V ι c t ∘ₗ ι.toLinearMap ∘ₗ (Yes c).subtype := B.ext fun j => by
        let X : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun r => δ • ((products V ι c 0).adjugate * products V ι c r)
        have e₁ : ask V ι c t (ι (c j)) = ∑ i, X (-t) i j • V t (ι (c i)) := by
          have := step w d' t 0 j
          rwa [w.none, zero_sub] at this
        have e₂ : ∀ i, ask V ι c s (V t (ι (c i))) = ∑ l, X (t - s) l i • V s (ι (c l)) := step w d' s t
        have e₃ : ∀ i, ask V ι c 0 (V s (ι (c i))) = ∑ l, X s l i • ι (c l) := fun i => by
          have := step w d' 0 s i
          rw [sub_zero] at this
          rw [this]
          exact Finset.sum_congr rfl fun l _ => by rw [w.none]; rfl
        show ι ((a (B j) : Yes c) : D) = ask V ι c 0 (ask V ι c s (ask V ι c t (ι ((B j : Yes c) : D))))
        rw [hB, e₁, map_sum]
        simp only [map_smul, e₂]
        rw [nest, map_sum]
        simp only [map_smul, e₃]
        rw [nest, show a (B j) = ∑ i, N i j • B i from Matrix.toLin_self B B N j, Submodule.coe_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Submodule.coe_smul, hB, map_smul]
        have eN : N = X s * (X (t - s) * X (-t)) := by simp only [N, X, smul_mul_smul_comm, done, mul_assoc]
        rw [eN]
      have := LinearMap.congr_fun this u
      rw [P0, P0]; exact this
    have c₁ : T ∘ₗ a = a ∘ₗ T := LinearMap.ext fun u => com a seen u
    have c₂ := congrArg (LinearMap.toMatrix B B) c₁
    rw [LinearMap.toMatrix_comp B B B, LinearMap.toMatrix_comp B B B, LinearMap.toMatrix_toLin] at c₂
    have c₂ : M * N = N * M := c₂
    rw [mul_smul_comm, smul_mul_assoc] at c₂
    exact smul_right_injective _ (mul_ne_zero (mul_ne_zero δ0 δ0) δ0) c₂
  have z := g (M - M 0 0 • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) (fun s t => by rw [sub_mul, mul_sub, all, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]) (by rw [sub_apply, smul_apply, one_apply_eq, smul_eq_mul, mul_one, sub_self])
  refine ⟨M 0 0, fun u => ?_⟩
  have : T = M 0 0 • LinearMap.id := (LinearMap.toMatrix B B).injective (by rw [map_smul, LinearMap.toMatrix_id]; exact sub_eq_zero.mp z)
  rw [this]; rfl

/-- **The questions fix the law.** Let a symmetry `V'` of the universe move the questions in the same way as `V`. Then it does the same as `V`, up to a number, to every state with a sharp reading. And a change of description that keeps
    the questions is a number on all that the clock shows. -/
theorem law {c : Fin (k + 1) → D} (seen : Time V ι ψ c) (d : (gram c).det ≠ 0) (g : Good 0 (products V ι c)) :
    (∀ V' : ℝ → J →ₗᵢ[ℂ] J, Moves (ask V ι c) V' → ∃ z : ℝ → ℂ, ∀ t y φ, ask V ι c y φ = φ → V' t φ = z t • V t φ) ∧
      ∀ W : J →L[ℂ] J, (∀ t x, W (ask V ι c t x) = ask V ι c t (W x)) → ∃ z : ℂ, ∀ Ψ t, ask V ι c t (W Ψ) = z • ask V ι c t Ψ := by
  obtain ⟨-, P, h, φ, p, rule, P0, -⟩ := seen
  have wh := whole w d g P0
  refine ⟨fun V' m => ?_, fun W keep => ?_⟩
  · obtain ⟨z, -, hz⟩ := law_fixed (asks w c) rule wh (moves w c) m
    refine ⟨z, fun t y φ hφ => ?_⟩
    obtain ⟨u, rfl⟩ := rule.onto y φ hφ
    exact hz t y u
  · obtain ⟨z, -, hz⟩ := nothing_free (asks w c) rule wh keep
    exact ⟨z, hz⟩

/-- **The questions fix the time and the law.** Let the question not come back. Let `R` be the bare set of the questions: `Q r` has no number, and only the difference between each two of them is given. Take any account of them: a
    time `t'` for the questions that fits these differences, and a symmetry `V'` of the universe that moves them along in this time. Then `t'` is the time `t`, up to the zero point, the unit and the direction, and `V'` does to every
    state with a sharp reading the same as `V`, up to a number. -/
theorem fixed {c : Fin (k + 1) → D} (l : Untold.Far V ι c) (seen : Time V ι ψ c) (d : (gram c).det ≠ 0) (g : Good 0 (products V ι c)) {R : Type*} {t : R → ℝ} (bij : Function.Bijective t) {κ : ℝ} {t' : R → ℝ} {E' : ℝ → J →ₗ[ℂ] J}
    {V' : ℝ → J →ₗᵢ[ℂ] J} (a' : Solely.Account (fun r => ask V ι c (t r)) (fun a b => ‖Untold.asked V ι c (t a) - Untold.asked V ι c (t b)‖) κ t' E' V') :
    ∃ b s : ℝ, s ≠ 0 ∧ (∀ r, t' r = b + s * t r) ∧ ∃ z : ℝ → ℂ, ∀ x y φ, ask V ι c y φ = φ → V' (s * x) φ = z x • V x φ := by
  obtain ⟨-, P, h, φ, p, rule, P0, -⟩ := seen
  obtain ⟨⟨κ₀, f⟩, -⟩ := Untold.untold w l bij (Q := fun r => Untold.asked V ι c (t r)) fun _ => rfl
  have a : Solely.Account (fun r => ask V ι c (t r)) (fun a b => ‖Untold.asked V ι c (t a) - Untold.asked V ι c (t b)‖) κ₀ t (ask V ι c) V := ⟨f, fun _ => rfl, moves w c⟩
  obtain ⟨b, s, hs, e, z, hz⟩ := Solely.alone (asks w c) rule (whole w d g P0) a a'
  have r : 0 < κ₀ / κ := div_pos f.pos a'.fits.pos
  refine ⟨b, s, by rcases hs with h | h <;> rw [h] <;> [exact r.ne'; exact (neg_lt_zero.mpr r).ne], e, z, fun x y φ hφ => ?_⟩
  obtain ⟨u, rfl⟩ := rule.onto y φ hφ
  exact hz x y u

/-- **No more can be fixed.** Any zero point and any unit, also a negative one, give an account of the same questions. -/
theorem free {c : Fin (k + 1) → D} (l : Untold.Far V ι c) {R : Type*} {t : R → ℝ} (bij : Function.Bijective t) (b : ℝ) {s : ℝ} (s0 : s ≠ 0) :
    ∃ κ, Solely.Account (fun r => ask V ι c (t r)) (fun a b => ‖Untold.asked V ι c (t a) - Untold.asked V ι c (t b)‖) κ (fun r => b + s * t r) (fun y => ask V ι c (s⁻¹ * (y - b))) fun x => V (s⁻¹ * x) := by
  obtain ⟨⟨κ, f⟩, -⟩ := Untold.untold w l bij (Q := fun r => Untold.asked V ι c (t r)) fun _ => rfl
  have p : 0 < |s| := abs_pos.mpr s0
  have e : ∀ x y, |b + s * t x - (b + s * t y)| = |s| * |t x - t y| := fun x y => by rw [show b + s * t x - (b + s * t y) = s * (t x - t y) by ring, abs_mul]
  refine ⟨κ / |s|, ⟨⟨?_, div_pos f.pos p, fun ε e0 => ?_, fun ε e0 => ?_⟩, fun r => ?_, ?_⟩⟩
  · refine ⟨fun x y h => bij.1 (mul_left_cancel₀ s0 (add_left_cancel h)), fun y => ?_⟩
    obtain ⟨r, hr⟩ := bij.2 (s⁻¹ * (y - b))
    exact ⟨r, by show b + s * t r = y; rw [hr, mul_inv_cancel_left₀ s0]; ring⟩
  · obtain ⟨δ, δ0, h⟩ := f.first (ε * |s|) (by positivity)
    refine ⟨|s| * δ, by positivity, fun x y hxy => ?_⟩
    rw [e] at hxy ⊢
    have := h x y (lt_of_mul_lt_mul_left hxy p.le)
    rwa [show κ / |s| * (|s| * |t x - t y|) = κ * |t x - t y| by field_simp, ← mul_assoc]
  · obtain ⟨δ, δ0, h⟩ := f.small (ε / |s|) (by positivity)
    refine ⟨δ, δ0, fun x y hxy => ?_⟩
    rw [e]
    have := h x y hxy
    rwa [lt_div_iff₀ p, mul_comm] at this
  · show ask V ι c (t r) = ask V ι c (s⁻¹ * (b + s * t r - b))
    rw [add_sub_cancel_left, inv_mul_cancel_left₀ s0]
  · refine ⟨fun x => by rw [mul_zero, w.none], fun x y z => by rw [mul_add, w.add], fun x y z => ?_⟩
    show V (s⁻¹ * x) (ask V ι c (s⁻¹ * (y - b)) z) = ask V ι c (s⁻¹ * (y + x - b)) (V (s⁻¹ * x) z)
    rw [(moves w c).shift]
    congr 2; ring

omit w in
/-- What a question can tell.
    It sees time: it supplies the rule that says what is the same state of the rest at different readings, and the rest has a history that obeys Schrödinger's equation and in which it does change.
    The time and the law do not have to be given: let somebody know nothing but the set of the questions, without order and without numbers, and how much each two of them differ. The time `t` fits these differences. Every time `t'` that
    fits them, with a symmetry `V'` of the universe that moves the questions along in this time, is the time `t` up to the zero point, the unit and the direction, and `V'` does to every state with a sharp reading the same as `V`, up to a
    number.
    And nothing is left free: a change of description that keeps the questions is a number on what the clock shows. -/
def Tells (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) (ψ : D →ₗ[ℂ] ℂ) (c : Fin k → D) : Prop := Time V ι ψ c ∧
  (∀ (R : Type) (t : R → ℝ), Function.Bijective t → (∃ κ, Pace.Fits (fun a b => ‖Untold.asked V ι c (t a) - Untold.asked V ι c (t b)‖) κ t) ∧ ∀ (κ : ℝ) (t' : R → ℝ) (E' : ℝ → J →ₗ[ℂ] J) (V' : ℝ → J →ₗᵢ[ℂ] J),
    Solely.Account (fun r => ask V ι c (t r)) (fun a b => ‖Untold.asked V ι c (t a) - Untold.asked V ι c (t b)‖) κ t' E' V' →
      ∃ b s : ℝ, s ≠ 0 ∧ (∀ r, t' r = b + s * t r) ∧ ∃ z : ℝ → ℂ, ∀ x y φ, ask V ι c y φ = φ → V' (s * x) φ = z x • V x φ) ∧
  ∀ W : J →L[ℂ] J, (∀ t x, W (ask V ι c t x) = ask V ι c t (W x)) → ∃ z : ℂ, ∀ Ψ t, ask V ι c t (W Ψ) = z • ask V ι c t Ψ

theorem tells {c : Fin (k + 1) → D} (f : Untold.Far V ι c) (s : Sees ι H ψ c) (g : Good 0 (products V ι c)) : Tells V ι ψ c :=
  ⟨time w s, fun _ _ bij => ⟨(Untold.untold w f bij fun _ => rfl).1, fun _ _ _ _ a => fixed w f (time w s) s.1 g bij a⟩, (law w (time w s) s.1 g).2⟩

omit w in
/-- **Almost every question.** If one question leaves only numbers free, and one sees change, then near every question there are questions that see change and leave only numbers free. On a suitable straight line through any question all but finitely many do. -/
theorem almost {a b : Fin (k + 2) → D} (g : Good 0 (products V ι a)) (s : Sees ι H ψ b) :
    Dense {c : Fin (k + 2) → D | Sees ι H ψ c ∧ Good 0 (products V ι c)} ∧
      ∀ c₀ : Fin (k + 2) → D, ∃ c₁ : Fin (k + 2) → D, {x : ℝ | ¬(Sees ι H ψ (fun i => c₀ i + (x : ℂ) • (c₁ i - c₀ i)) ∧ Good 0 (products V ι fun i => c₀ i + (x : ℂ) • (c₁ i - c₀ i)))}.Finite := by
  -- One question that is good in both ways.
  obtain ⟨c₁, h₁, g₁⟩ : ∃ c : Fin (k + 2) → D, Sees ι H ψ c ∧ Good 0 (products V ι c) := by
    have hb := Boundless.line s a
    have ga : Good 0 (products V ι fun i => a i + ((0 : ℝ) : ℂ) • (b i - a i)) := by simpa using g
    obtain ⟨x, hx⟩ := (hb.union (line ga)).infinite_compl.nonempty
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hx
    exact ⟨_, not_not.mp hx.1, not_not.mp hx.2⟩
  have fin : ∀ c₀ : Fin (k + 2) → D, {x : ℝ | ¬(Sees ι H ψ (fun i => c₀ i + (x : ℂ) • (c₁ i - c₀ i)) ∧ Good 0 (products V ι fun i => c₀ i + (x : ℂ) • (c₁ i - c₀ i)))}.Finite := fun c₀ => by
    have g' : Good 0 (products V ι fun i => c₀ i + ((1 : ℝ) : ℂ) • (c₁ i - c₀ i)) := by simpa using g₁
    refine ((Boundless.line h₁ c₀).union (line g')).subset fun x hx => ?_
    by_contra q
    rw [Set.mem_union, not_or] at q
    exact hx ⟨not_not.mp q.1, not_not.mp q.2⟩
  refine ⟨fun c₀ => ?_, fun c₀ => ⟨c₁, fin c₀⟩⟩
  have t : Tendsto (fun s : ℝ => fun i => c₀ i + (s : ℂ) • (c₁ i - c₀ i)) (𝓝[≠] 0) (𝓝 c₀) := by
    have : Continuous fun s : ℝ => fun i => c₀ i + (s : ℂ) • (c₁ i - c₀ i) := by fun_prop
    have := this.tendsto 0
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto t ?_
  have f := (fin c₀).subset (Set.diff_subset (t := {0}))
  have : ({x : ℝ | ¬(Sees ι H ψ (fun i => c₀ i + (x : ℂ) • (c₁ i - c₀ i)) ∧ Good 0 (products V ι fun i => c₀ i + (x : ℂ) • (c₁ i - c₀ i)))} \ {0})ᶜ ∈ 𝓝 (0 : ℝ) := f.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with s h₂ h₃
  by_contra q
  exact h₂ ⟨q, h₃⟩

#print axioms line
#print axioms step
#print axioms whole
#print axioms law
#print axioms fixed
#print axioms free
#print axioms tells
#print axioms almost
end Bare
