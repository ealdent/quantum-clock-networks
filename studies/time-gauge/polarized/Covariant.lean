import Clocks
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/- **Time carries the rate operator along.** To wait for the time `s` and then to ask for the rate of a clock is the same as to ask for the rate at the event that is later by `s`. First this file shows how a unitary map carries along everything that `Reciprocal` and `Applied` make from an observable. Then it shows the rule for the metric between two dampings, for the averages, for the determinants, and for the rate. -/
namespace Covariant
open Topology Filter
open scoped InnerProductSpace ComplexConjugate

section general
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator carried along by a unitary map. -/
noncomputable def carry (U : H ≃ₗᵢ[ℂ] H) : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun A := (U : H →L[ℂ] H) ∘L (A ∘L (U.symm : H →L[ℂ] H))
  map_one' := by ext v; exact U.apply_symm_apply v
  map_mul' A B := by
    ext v
    show U (A (B (U.symm v))) = U (A (U.symm (U (B (U.symm v)))))
    rw [U.symm_apply_apply]
  map_zero' := by ext v; exact U.map_zero
  map_add' A B := by ext v; exact U.map_add _ _
  commutes' k := by
    ext v
    show U (k • U.symm v) = k • v
    rw [map_smul, U.apply_symm_apply]
  map_star' A := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro v w
    show ⟪U (ContinuousLinearMap.adjoint A (U.symm v)), w⟫_ℂ = ⟪v, U (A (U.symm w))⟫_ℂ
    rw [← U.symm.inner_map_map, U.symm_apply_apply, ContinuousLinearMap.adjoint_inner_left, ← U.inner_map_map, U.apply_symm_apply]

theorem carry_at (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) (v : H) : carry U A (U v) = U (A v) := by
  show U (A (U.symm (U v))) = _
  rw [U.symm_apply_apply]

theorem carry_continuous (U : H ≃ₗᵢ[ℂ] H) : Continuous (carry U) := by
  show Continuous fun A : H →L[ℂ] H => (U : H →L[ℂ] H) ∘L (A ∘L (U.symm : H →L[ℂ] H))
  fun_prop

theorem carry_self (U : H ≃ₗᵢ[ℂ] H) {A : H →L[ℂ] H} (h : IsSelfAdjoint A) : IsSelfAdjoint (carry U A) := by
  rw [IsSelfAdjoint, ← map_star, h.star_eq]

/-- Functions of a symmetric operator are carried along. -/
theorem carry_apply (U : H ≃ₗᵢ[ℂ] H) {f : ℝ → ℂ} (hf : Continuous f) {C : H →L[ℂ] H} (hC : IsSelfAdjoint C) : Applied.apply f (carry U C) = carry U (Applied.apply f C) :=
  (StarAlgHom.map_cfc (carry U) (fun z : ℂ => f z.re) C (hf.comp Complex.continuous_re).continuousOn (carry_continuous U) hC.isStarNormal (carry_self U hC).isStarNormal).symm

/-- So is the motion that it drives. -/
theorem carry_drive (U : H ≃ₗᵢ[ℂ] H) (θ : ℝ) (R : H →L[ℂ] H) : Applied.drive θ (carry U R) = carry U (Applied.drive θ R) := by
  rw [Applied.drive, Applied.drive, NormedSpace.map_exp ℂ (carry U) (carry_continuous U), map_smul]

open Reciprocal

/-- The operator `(1 + |X|²)⁻¹` is carried along if the observable `X` is. -/
theorem carry_under (U : H ≃ₗᵢ[ℂ] H) (ι : E →ₗᵢ[ℂ] H) {p : E → E} (onto : Function.Surjective p) (hp : ∀ v, U (ι v) = ι (p v)) {X X' : E →ₗ[ℂ] H} (h : ∀ v, X' (p v) = U (X v)) : under ι X' = carry U (under ι X) := by
  let W := LinearIsometryEquiv.piLpCongrRight 2 (𝕜 := ℂ) fun _ : Fin 2 => U
  have W0 : ∀ (q : Pairs H) i, W q i = U (q i) := fun q i => rfl
  have g : ∀ v, both ι X' (p v) = W (both ι X v) := fun v => by
    ext i
    rw [W0]
    fin_cases i
    · exact (hp v).symm
    · exact h v
  have f : ∀ k : H, front (U k) = W (front k) := fun k => by
    ext i
    rw [W0]
    fin_cases i
    · rfl
    · exact U.map_zero.symm
  have pr : ∀ k : H, press ι X' (U k) = W (press ι X k) := fun k => by
    show (graph ι X').starProjection (front (U k)) = W ((graph ι X).starProjection (front k))
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · have m : (graph ι X).starProjection (front k) ∈ closure (LinearMap.range (both ι X) : Set (Pairs H)) := Submodule.starProjection_apply_mem (graph ι X) (front k)
      refine map_mem_closure W.continuous m ?_
      rintro _ ⟨v, rfl⟩
      exact ⟨p v, g v⟩
    · rw [graph, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
      rintro _ ⟨v', rfl⟩
      obtain ⟨v, rfl⟩ := onto v'
      rw [g, f, ← map_sub, W.inner_map_map]
      exact (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal (K := graph ι X) (front k)) _ (subset_closure ⟨v, rfl⟩)
  ext k
  show under ι X' k = U (under ι X (U.symm k))
  have e : k = U (U.symm k) := (U.apply_symm_apply k).symm
  conv_lhs => rw [e, under_first, pr, W0]
  rw [under_first]
end general

section waves
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Large Firm Reversed Weighed Offaxis Determinants Regained Adjoined Paced Applied Corner Clocks
open MeasureTheory

theorem slide_swap (k m : Ahead) (q : Waves) : slide k (slide m q) = slide m (slide k q) := by
  rw [slide_add, slide_add]
  exact congrArg (fun k => slide k q) (Subtype.ext (add_comm _ _))

theorem slide_pass (k : Ahead) (t : ℝ) (q : Waves) : slide k (pass t q) = pass t (slide k q) := slide_swap k (later t) q

/-- **The metric between two dampings goes along with time.** -/
theorem between_pass {r : ℝ} (hr : 1 / 2 < r) (w t : ℝ) (a b : Bool) (u : Waves) : between hr w a b (pass t u) = pass t (between hr (w + t) a b u) := by
  rw [between, between, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e : (⟨_, damped hr (pass t u)⟩ : Deep (1 / 2)) = ⟨pass t (slide (ahead r (by linarith)) u), pass_deep t (damped hr u)⟩ := Subtype.ext (slide_pass _ t u)
  have z : shifted (later t) (mid hr (w + t)) = mid hr w := Subtype.ext (by
    show ((r : ℂ) - ((w + t : ℝ) : ℂ) * Complex.I) + t * Complex.I = r - w * Complex.I
    push_cast
    ring)
  rw [e, feel_pass b d w t ⟨_, damped hr u⟩, pass_create, z, slide_pass]

/-- Products of them go along as well. -/
theorem meters_pass {r : ℝ} (hr : 1 / 2 < r) (c s : ℝ) (l : List ((Bool × Bool) × ℝ)) (u : Waves) : meters hr c l (pass (c * s) u) = pass (c * s) (meters hr c (l.map fun x => (x.1, x.2 + s)) u) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show between hr (c * x.2) x.1.1 x.1.2 (meters hr c l (pass (c * s) u)) = pass (c * s) (between hr (c * (x.2 + s)) x.1.1 x.1.2 (meters hr c (l.map fun x => (x.1, x.2 + s)) u))
    rw [ih, between_pass, mul_add]

theorem time_back (t : ℝ) (x : Space) : time t (time (-t) x) = x := by rw [← time_add, add_neg_cancel, time_zero]

/-- Going on in time, as a unitary map. -/
noncomputable def going (t : ℝ) : Space ≃ₗᵢ[ℂ] Space := LinearIsometryEquiv.ofSurjective (time t) fun x => ⟨time (-t) x, time_back t x⟩

theorem going_at (t : ℝ) (x : Space) : going t x = time t x := rfl

theorem pass_onto (t : ℝ) : Function.Surjective (pass t) := fun q => ⟨pass (-t) q, by
  apply into.injective
  rw [← time_into, ← time_into, time_back]⟩

variable {n : ℕ}

theorem products_pass {r : ℝ} (hr : 1 / 2 < r) (c s : ℝ) {q : Fin n → ℝ → Bool × Bool → ℂ} (hq : ∀ i b, Continuous fun φ => q i φ b) (x : Fin n → ℝ × ℝ) (ord : List (Fin n)) (u : Waves) :
    products hr c q x ord (pass (c * s) u) = time (c * s) (products hr c q (fun i => ((x i).1, (x i).2 + s)) ord u) := by
  refine Eq.trans ?_ ((time (c * s)).toContinuousLinearMap.integral_comp_comm (turning_averaged hr c hq (fun i => ((x i).1, (x i).2 + s)) ord u))
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  show ∑ B, weight q θ B • into (meters hr c (entries ord B (instants x θ)) (pass (c * s) u)) = time (c * s) (∑ B, weight q θ B • into (meters hr c (entries ord B (instants (fun i => ((x i).1, (x i).2 + s)) θ)) u))
  rw [map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  have e : (entries ord B (instants x θ)).map (fun y => (y.1, y.2 + s)) = entries ord B (instants (fun i => ((x i).1, (x i).2 + s)) θ) := by
    rw [entries, entries, List.map_map]
    refine List.map_congr_left fun i _ => Prod.ext rfl ?_
    show (x i).2 + (x i).1 * Real.cos (θ i) + s = (x i).2 + s + (x i).1 * Real.cos (θ i)
    ring
  rw [map_smul, time_into, meters_pass, e]

/-- **The determinants go along with time.** -/
theorem matrix_pass {r : ℝ} (hr : 1 / 2 < r) (c s : ℝ) {q : Fin n → Fin n → ℝ → Bool × Bool → ℂ} (hq : ∀ i j b, Continuous fun φ => q i j φ b) (ρ τ : ℝ) (ord : List (Fin n)) (u : Waves) :
    matrix hr c hq (ρ, τ) ord (pass (c * s) u) = time (c * s) (matrix hr c hq (ρ, τ + s) ord u) := by
  show Determinants.determinant hr c q (ρ, τ) ord (pass (c * s) u) = time (c * s) (Determinants.determinant hr c q (ρ, τ + s) ord u)
  rw [Determinants.determinant, Determinants.determinant, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, products_pass hr c s (fun i b => hq i _ b)]

theorem fade_pass (t : ℝ) (u : Waves) : fade (pass t u) = time t (fade u) := by
  rw [fade, LinearMap.comp_apply, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, time_into, slide_pass]

/-- A power of an observable goes along if the observable does. -/
theorem power_carried {Λ : ℝ} (Λ1 : 1 ≤ Λ) (p t : ℝ) {X X' : Waves →ₗ[ℂ] Space} (h : ∀ u, X' (pass t u) = time t (X u)) : power p Λ X' = carry (going t) (power p Λ X) := by
  rw [power, power, carry_under (going t) into (pass_onto t) (time_into t) h, carry_apply (going t) (power_continuous Λ1 p) (Reciprocal.under_self into X)]

/-- **Time carries the rate operator along.** -/
theorem rate_carried {b : ℝ} (hb : 1 / 2 < b) (N : ℕ) {Λ : ℝ} (Λ1 : 1 ≤ Λ) (ρ τ s c : ℝ) : Clocks.rate hb N Λ (ρ, τ) c = carry (going (c * s)) (Clocks.rate hb N Λ (ρ, τ + s) c) := by
  have h : half hb N Λ (ρ, τ) c = carry (going (c * s)) (half hb N Λ (ρ, τ + s) c) := by
    let C := carry (going (c * s))
    let A := power (1 / 4) Λ (Clocks.large hb N (ρ, τ + s) c)
    let B := power (-(1 / 8)) Λ (small hb N (ρ, τ + s) c)
    let D := power (-(b * (N + 1) / 2)) Λ fade
    have h1 : power (1 / 4) Λ (Clocks.large hb N (ρ, τ) c) = C A := power_carried Λ1 _ (c * s) (matrix_pass hb c s (more_continuous N) ρ τ (rows _))
    have h2 : power (-(1 / 8)) Λ (small hb N (ρ, τ) c) = C B := power_carried Λ1 _ (c * s) (matrix_pass hb c s (mode_continuous N) ρ τ (rows _))
    have h3 : D = C D := power_carried Λ1 _ (c * s) (fade_pass (c * s))
    show power (1 / 4) Λ (Clocks.large hb N (ρ, τ) c) * (power (-(1 / 8)) Λ (small hb N (ρ, τ) c) * D) = C (A * (B * D))
    rw [map_mul, map_mul, ← h3, h1, h2]
  rw [Clocks.rate, Clocks.rate, h, ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  exact (map_mul (carry (going (c * s))) _ _).symm

/-- Waiting and then driving by the rate at the start is driving by the later rate and then waiting. -/
theorem drive_carried {b : ℝ} (hb : 1 / 2 < b) (N : ℕ) {Λ : ℝ} (Λ1 : 1 ≤ Λ) (θ ρ s c : ℝ) (v : Space) : drive θ (Clocks.rate hb N Λ (ρ, 0) c) (time (c * s) v) = time (c * s) (drive θ (Clocks.rate hb N Λ (ρ, s) c) v) := by
  rw [rate_carried hb N Λ1 ρ 0 s c, zero_add, carry_drive]
  exact carry_at (going (c * s)) _ v
end waves

#print axioms carry_at
#print axioms carry_continuous
#print axioms carry_self
#print axioms carry_apply
#print axioms carry_drive
#print axioms carry_under
#print axioms slide_swap
#print axioms slide_pass
#print axioms between_pass
#print axioms meters_pass
#print axioms time_back
#print axioms going_at
#print axioms pass_onto
#print axioms products_pass
#print axioms matrix_pass
#print axioms fade_pass
#print axioms power_carried
#print axioms rate_carried
#print axioms drive_carried
end Covariant
