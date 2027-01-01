import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/- Almost every question sees change, in a universe with infinitely many states. An unchanging state of such a universe usually has no finite length, so it is only known by its products `ψ x` with the states `x` in the
   domain `D` of the energy operator. A question with finitely many "yes" states is given by independent states `c i` in this domain. -/
namespace Boundless
open Matrix Polynomial Filter Topology
open scoped InnerProductSpace

section ring
variable {m A B : Type*} [Fintype m] [DecidableEq m] [CommRing A] [CommRing B] (f : A →+* B)

/-- `G` holds the products of the states `c i`, `M` the averaged energy, and `v` the products with the state of the universe. Then `state` is the state of the rest and `speed` its rate of change, up to factors. -/
def state (G : Matrix m m A) (v : m → A) : m → A := G.adjugate *ᵥ v
def speed (G M : Matrix m m A) (v : m → A) : m → A := G.adjugate *ᵥ (M *ᵥ state G v)
def turn (G M : Matrix m m A) (v : m → A) (i j : m) : A := state G v i * speed G M v j - state G v j * speed G M v i

theorem turn_map (G M : Matrix m m A) (v : m → A) (i j : m) : f (turn G M v i j) = turn (G.map f) (M.map f) (f ∘ v) i j := by
  have a : (G.adjugate).map f = (G.map f).adjugate := RingHom.map_adjugate f G
  have s : f ∘ state G v = state (G.map f) (f ∘ v) := funext fun i => by
    unfold state; rw [Function.comp_apply, RingHom.map_mulVec, a]
  have r : f ∘ speed G M v = speed (G.map f) (M.map f) (f ∘ v) := funext fun i => by
    unfold speed
    rw [Function.comp_apply, RingHom.map_mulVec, a, ← s]
    congr 2; funext j; exact RingHom.map_mulVec f M _ j
  have s' := fun i => congrFun s i
  have r' := fun i => congrFun r i
  simp only [Function.comp_apply] at s' r'
  unfold turn
  rw [map_sub, map_mul, map_mul, s', s', r', r']

end ring

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J] (ι : D →ₗᵢ[ℂ] J) (H : D →ₗ[ℂ] J) (ψ : D →ₗ[ℂ] ℂ)
variable {m : Type*} [Fintype m] [DecidableEq m]

def gram (c : m → D) : Matrix m m ℂ := Matrix.of fun i j => ⟪c i, c j⟫_ℂ
def mean (c : m → D) : Matrix m m ℂ := Matrix.of fun i j => ⟪ι (c i), H (c j)⟫_ℂ
def part (c : m → D) : m → ℂ := fun i => starRingEnd ℂ (ψ (c i))

/-- The question sees change. -/
def Sees (c : m → D) : Prop := (gram c).det ≠ 0 ∧ ∃ i j, turn (gram c) (mean ι H c) (part ψ c) i j ≠ 0

/-- The state of the rest, up to a factor. -/
def rest (c : m → D) : D := ∑ j, state (gram c) (part ψ c) j • c j

variable {ι H ψ}

theorem rest_part (c : m → D) (i : m) : ⟪c i, rest ψ c⟫_ℂ = (gram c).det * starRingEnd ℂ (ψ (c i)) := by
  have e : ⟪c i, rest ψ c⟫_ℂ = (gram c *ᵥ state (gram c) (part ψ c)) i := by
    unfold rest; rw [inner_sum]
    simp only [inner_smul_right, mulVec, dotProduct, gram, Matrix.of_apply, mul_comm]
  rw [e]; unfold state
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]; rfl

/-- **What `Sees` says.** The state `rest` of the rest has the products with the "yes" states that the state of the universe has. The question sees change if and only if this is not a state of fixed averaged energy. -/
theorem means (c : m → D) (d : (gram c).det ≠ 0) : Sees ι H ψ c ↔ ¬∃ k : ℂ, ∀ i, ⟪ι (c i), H (rest ψ c)⟫_ℂ = k * ⟪c i, rest ψ c⟫_ℂ := by
  set a := state (gram c) (part ψ c) with ha
  have eM : ∀ i, ⟪ι (c i), H (rest ψ c)⟫_ℂ = (mean ι H c *ᵥ a) i := fun i => by
    unfold rest; rw [map_sum, inner_sum]
    simp only [map_smul, inner_smul_right, mulVec, dotProduct, mean, Matrix.of_apply, mul_comm, ← ha]
  have eG : ∀ i, ⟪c i, rest ψ c⟫_ℂ = (gram c *ᵥ a) i := fun i => by
    unfold rest; rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, mul_comm]; rfl
  have key : (∃ k : ℂ, ∀ i, ⟪ι (c i), H (rest ψ c)⟫_ℂ = k * ⟪c i, rest ψ c⟫_ℂ) ↔ ∃ k : ℂ, speed (gram c) (mean ι H c) (part ψ c) = k • a := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k * (gram c).det, ?_⟩
      have : mean ι H c *ᵥ a = k • (gram c *ᵥ a) := funext fun i => by rw [← eM, hk, eG]; rfl
      unfold speed; rw [← ha, this, mulVec_smul, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_smul]
    · rintro ⟨k, hk⟩
      refine ⟨k / (gram c).det, fun i => ?_⟩
      have := congrArg (gram c *ᵥ ·) hk
      simp only [speed, ← ha] at this
      rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mulVec_smul] at this
      have := congrFun this i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [eM, eG, div_mul_eq_mul_div, eq_div_iff d, ← this, mul_comm]
  rw [key]
  constructor
  · rintro ⟨-, i, j, h⟩ ⟨k, hk⟩
    apply h
    unfold turn; rw [hk, ← ha]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · intro h
    refine ⟨d, ?_⟩
    by_contra q
    push_neg at q
    apply h
    set b := speed (gram c) (mean ι H c) (part ψ c) with hb
    have q' : ∀ i j, a i * b j = a j * b i := fun i j => sub_eq_zero.mp (q i j)
    by_cases z : a = 0
    · refine ⟨0, ?_⟩
      rw [hb]; unfold speed; rw [← ha, z, mulVec_zero, mulVec_zero, smul_zero]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp z
      refine ⟨b i / a i, funext fun j => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, q' i j, mul_comm]

/-- **On a straight line of questions all but finitely many see change, if one does.** -/
theorem line {c₁ : m → D} (h : Sees ι H ψ c₁) (c₀ : m → D) : {s : ℝ | ¬Sees ι H ψ fun i => c₀ i + (s : ℂ) • (c₁ i - c₀ i)}.Finite := by
  obtain ⟨d₁, i, j, t₁⟩ := h
  let e : m → D := fun i => c₁ i - c₀ i
  let G : Matrix m m ℂ[X] := Matrix.of fun i j => C ⟪c₀ i, c₀ j⟫_ℂ + X * C (⟪c₀ i, e j⟫_ℂ + ⟪e i, c₀ j⟫_ℂ) + X ^ 2 * C ⟪e i, e j⟫_ℂ
  let M : Matrix m m ℂ[X] := Matrix.of fun i j => C ⟪ι (c₀ i), H (c₀ j)⟫_ℂ + X * C (⟪ι (c₀ i), H (e j)⟫_ℂ + ⟪ι (e i), H (c₀ j)⟫_ℂ) + X ^ 2 * C ⟪ι (e i), H (e j)⟫_ℂ
  let v : m → ℂ[X] := fun i => C (starRingEnd ℂ (ψ (c₀ i))) + X * C (starRingEnd ℂ (ψ (e i)))
  let p : ℂ[X] := G.det * turn G M v i j
  let c : ℝ → m → D := fun s i => c₀ i + (s : ℂ) • e i
  have eG : ∀ s : ℝ, G.map (evalRingHom (s : ℂ)) = gram (c s) := fun s => by
    ext k l
    simp only [G, gram, c, Matrix.map_apply, Matrix.of_apply, coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X, eval_pow, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; ring
  have eM : ∀ s : ℝ, M.map (evalRingHom (s : ℂ)) = mean ι H (c s) := fun s => by
    ext k l
    simp only [M, mean, c, Matrix.map_apply, Matrix.of_apply, coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X, eval_pow, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; ring
  have ev : ∀ s : ℝ, (evalRingHom (s : ℂ)) ∘ v = part ψ (c s) := fun s => by
    funext k
    simp only [v, part, c, Function.comp_apply, coe_evalRingHom, eval_add, eval_mul, eval_C, eval_X, map_add, map_smul, smul_eq_mul, map_mul, Complex.conj_ofReal]
  have ep : ∀ s : ℝ, p.eval (s : ℂ) = (gram (c s)).det * turn (gram (c s)) (mean ι H (c s)) (part ψ (c s)) i j := fun s => by
    have t := turn_map (evalRingHom (s : ℂ)) G M v i j
    have d : (evalRingHom (s : ℂ)) G.det = (gram (c s)).det := by rw [RingHom.map_det, RingHom.mapMatrix_apply, eG]
    rw [eG, eM, ev] at t
    rw [← t, ← d, ← map_mul]; rfl
  have c1 : c 1 = c₁ := funext fun i => by simp [c, e]
  have p0 : p ≠ 0 := fun z => by
    have := ep 1
    rw [z, eval_zero, c1] at this
    exact mul_ne_zero d₁ t₁ this.symm
  refine (p.roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn).subset fun s hs => ?_
  by_contra r
  have : p.eval (s : ℂ) ≠ 0 := fun z => r (by simp [p0, z])
  rw [ep] at this
  exact hs ⟨left_ne_zero_of_mul this, i, j, right_ne_zero_of_mul this⟩

/-- States that are independent have a table of products with a determinant other than zero. -/
theorem gram_ne {c : m → D} (ind : LinearIndependent ℂ c) : (gram c).det ≠ 0 := fun d => by
  obtain ⟨a, a0, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr d
  have z : ⟪∑ j, a j • c j, ∑ j, a j • c j⟫_ℂ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ⟪c i, ∑ j, a j • c j⟫_ℂ = (gram c *ᵥ a) i := by
      rw [inner_sum]; simp only [inner_smul_right, mulVec, dotProduct, gram, Matrix.of_apply, mul_comm]
    rw [inner_smul_left, this, ha]; simp
  exact a0 (funext fun j => Fintype.linearIndependent_iff.mp ind a (inner_self_eq_zero.mp z) j)

theorem longer {W : Type*} [AddCommGroup W] [Module ℂ W] (big : ¬FiniteDimensional ℂ W) {y : W} (y0 : y ≠ 0) (k : ℕ) : ∃ v : Fin (k + 1) → W, LinearIndependent ℂ v ∧ v 0 = y := by
  have room : Cardinal.aleph0 ≤ Module.rank ℂ W := not_lt.mp fun h => big (Module.rank_lt_aleph0_iff.mp h)
  induction k with
  | zero => exact ⟨![y], by simpa [LinearIndependent.pair_iff, linearIndependent_unique_iff] using y0, rfl⟩
  | succ k ih =>
    obtain ⟨v, hv, h0⟩ := ih
    obtain ⟨u, hu⟩ := exists_linearIndependent_snoc_of_lt_rank hv ((Cardinal.nat_lt_aleph0 _).trans_le room)
    exact ⟨Fin.snoc v u, hu, by rw [← h0]; exact Fin.snoc_castSucc (α := fun _ => W) u v 0⟩

/-- **A question that sees change.** Let the energy take a state `x`, seen by the universe, partly to a state `y` that is at right angles to `x` and not seen by the universe. Then `x`, `y` and any further states that are
    not seen and at right angles to `x` make such a question. -/
theorem found {x y : D} (hx : ψ x ≠ 0) (xy : ⟪x, y⟫_ℂ = 0) (hy : ψ y = 0) (go : ⟪ι y, H x⟫_ℂ ≠ 0) (big : ¬FiniteDimensional ℂ (LinearMap.ker ψ ⊓ LinearMap.ker (innerₛₗ ℂ x) : Submodule ℂ D)) (k : ℕ) :
    ∃ c : Fin (k + 2) → D, Sees ι H ψ c := by
  have x0 : x ≠ 0 := fun h => hx (by rw [h, map_zero])
  have X0 : ⟪x, x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr x0
  have y0 : y ≠ 0 := fun h => go (by rw [h, map_zero, inner_zero_left])
  obtain ⟨v, hv, v0⟩ := longer big (y := ⟨y, hy, xy⟩) (fun h => y0 (congrArg Subtype.val h)) k
  have vψ : ∀ j, ψ (v j) = 0 := fun j => (v j).2.1
  have vx : ∀ j, ⟪x, (v j : D)⟫_ℂ = 0 := fun j => (v j).2.2
  let c : Fin (k + 2) → D := Fin.cons x fun j => (v j : D)
  have ind : LinearIndependent ℂ c := by
    rw [linearIndependent_fin_cons]
    refine ⟨hv.map' (Submodule.subtype _) (Submodule.ker_subtype _), fun h => X0 ?_⟩
    have : Submodule.span ℂ (Set.range fun j => (v j : D)) ≤ LinearMap.ker (innerₛₗ ℂ x) := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact vx j)
    exact this h
  have d := gram_ne ind
  let κ : ℂ := (gram c).det * starRingEnd ℂ (ψ x) / ⟪x, x⟫_ℂ
  have κ0 : κ ≠ 0 := div_ne_zero (mul_ne_zero d ((map_ne_zero _).mpr hx)) X0
  have r : rest ψ c = κ • x := by
    have p : ∀ i, ⟪c i, rest ψ c - κ • x⟫_ℂ = 0 := fun i => by
      rw [inner_sub_right, rest_part, inner_smul_right]
      refine Fin.cases ?_ (fun j => ?_) i
      · show (gram c).det * starRingEnd ℂ (ψ x) - κ * ⟪x, x⟫_ℂ = 0
        rw [div_mul_cancel₀ _ X0, sub_self]
      · show (gram c).det * starRingEnd ℂ (ψ (v j)) - κ * ⟪(v j : D), x⟫_ℂ = 0
        rw [vψ, map_zero, mul_zero, ← inner_conj_symm, vx, map_zero, mul_zero, sub_self]
    have s : rest ψ c - κ • x ∈ Submodule.span ℂ (Set.range c) :=
      Submodule.sub_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    have o : Submodule.span ℂ (Set.range c) ≤ LinearMap.ker (innerₛₗ ℂ (rest ψ c - κ • x)) := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      show ⟪rest ψ c - κ • x, c i⟫_ℂ = 0
      rw [← inner_conj_symm, p, map_zero])
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (o s))
  refine ⟨c, (means c d).mpr ?_⟩
  rintro ⟨q, hq⟩
  have c1 : c 1 = y := by show ((v 0 : _) : D) = y; rw [v0]
  have := hq 1
  rw [r, c1, map_smul, inner_smul_right, inner_smul_right, ← inner_conj_symm y x, xy, map_zero, mul_zero, mul_zero] at this
  exact mul_ne_zero κ0 go this

/-- **Almost every question sees change in an infinite universe.** Let the state of the universe have no finite length: `ψ` is not continuous. Let the energy be anything but a number. Then for every number of "yes" states
    from two on, near every question there are questions that see the rest change, and on a suitable straight line through it all but finitely many do. For an unchanging state the only energy that is a number is zero. -/
theorem endless (dense : DenseRange ι) (long : ¬Continuous ψ) (H0 : ∀ μ : ℂ, ∃ x, H x ≠ μ • ι x) (k : ℕ) :
    Dense {c : Fin (k + 2) → D | Sees ι H ψ c} ∧ ∀ c₀ : Fin (k + 2) → D, ∃ c₁ : Fin (k + 2) → D, {s : ℝ | ¬Sees ι H ψ fun i => c₀ i + (s : ℂ) • (c₁ i - c₀ i)}.Finite := by
  obtain ⟨c₁, h₁⟩ : ∃ c : Fin (k + 2) → D, Sees ι H ψ c := by
    by_contra none
    push_neg at none
    -- At right angles to a state that is seen, the states that are not seen are dense.
    have A : ∀ x, ψ x ≠ 0 → ∀ w, ⟪x, w⟫_ℂ = 0 → ⟪ι w, H x⟫_ℂ = 0 := fun x hx => by
      have x0 : x ≠ 0 := fun h => hx (by rw [h, map_zero])
      have X0 : ⟪x, x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr x0
      let X : Submodule ℂ D := LinearMap.ker (innerₛₗ ℂ x)
      let φ : X →ₗ[ℂ] ℂ := ψ.domRestrict X
      -- What is left of a state after its part along `x` is taken away.
      let R : D → X := fun z => ⟨z - (⟪x, z⟫_ℂ / ⟪x, x⟫_ℂ) • x, by show ⟪x, z - (⟪x, z⟫_ℂ / ⟪x, x⟫_ℂ) • x⟫_ℂ = 0; rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ X0, sub_self]⟩
      have cR : Continuous R := Continuous.subtype_mk (by fun_prop) _
      have sp : ∀ z, ψ z = φ (R z) + ⟪x, z⟫_ℂ / ⟪x, x⟫_ℂ * ψ x := fun z => by
        show ψ z = ψ (z - (⟪x, z⟫_ℂ / ⟪x, x⟫_ℂ) • x) + _
        rw [map_sub, map_smul, smul_eq_mul, sub_add_cancel]
      have nφ : ¬Continuous φ := fun h => long (by
        have : (ψ : D → ℂ) = fun z => φ (R z) + ⟪x, z⟫_ℂ / ⟪x, x⟫_ℂ * ψ x := funext sp
        rw [this]; fun_prop)
      have dk : Dense (LinearMap.ker φ : Set X) := (LinearMap.isClosed_or_dense_ker φ).resolve_left fun h => nφ (φ.continuous_iff_isClosed_ker.mpr h)
      have big : ¬FiniteDimensional ℂ (LinearMap.ker ψ ⊓ LinearMap.ker (innerₛₗ ℂ x) : Submodule ℂ D) := fun h => nφ (by
        have : FiniteDimensional ℂ (LinearMap.ker φ) := by
          let g : LinearMap.ker φ →ₗ[ℂ] (LinearMap.ker ψ ⊓ LinearMap.ker (innerₛₗ ℂ x) : Submodule ℂ D) :=
            { toFun := fun u => ⟨u.1.1, u.2, u.1.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          exact FiniteDimensional.of_injective g fun u v e => Subtype.ext (Subtype.ext (show (u.1.1 : D) = v.1.1 from congrArg (fun w => (w.1 : D)) e))
        have : FiniteDimensional ℂ (X ⧸ LinearMap.ker φ) := φ.quotKerEquivRange.symm.finiteDimensional
        have : FiniteDimensional ℂ X := Module.Finite.of_submodule_quotient (LinearMap.ker φ)
        exact φ.continuous_of_finiteDimensional)
      have z : (fun w : X => ⟪ι w, H x⟫_ℂ) = fun _ => 0 := Continuous.ext_on dk (by fun_prop) continuous_const fun y hy => by
        by_contra go
        obtain ⟨c, hc⟩ := found hx (show ⟪x, (y : D)⟫_ℂ = 0 from y.2) hy go big k
        exact none c hc
      exact fun w hw => congrFun z ⟨w, hw⟩
    have B : ∀ x, ψ x ≠ 0 → ∃ μ : ℂ, H x = μ • ι x := fun x hx => by
      have X0 : ⟪x, x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr fun h => hx (by rw [h, map_zero])
      refine ⟨⟪ι x, H x⟫_ℂ / ⟪x, x⟫_ℂ, ?_⟩
      have e : ∀ z, ⟪ι z, H x - (⟪ι x, H x⟫_ℂ / ⟪x, x⟫_ℂ) • ι x⟫_ℂ = 0 := fun z => by
        have a := A x hx (z - (⟪x, z⟫_ℂ / ⟪x, x⟫_ℂ) • x) (by rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ X0, sub_self])
        rw [map_sub, map_smul, inner_sub_left, inner_smul_left, map_div₀, inner_conj_symm, inner_conj_symm, sub_eq_zero] at a
        rw [inner_sub_right, inner_smul_right, ι.inner_map_map, a]; ring
      have f : (fun v => ⟪v, H x - (⟪ι x, H x⟫_ℂ / ⟪x, x⟫_ℂ) • ι x⟫_ℂ) = fun _ => 0 := dense.equalizer (by fun_prop) continuous_const (funext e)
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (congrFun f _))
    -- So the energy is one number.
    obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := by
      by_contra q; push_neg at q
      exact long (by rw [show (ψ : D → ℂ) = fun _ => 0 from funext q]; exact continuous_const)
    obtain ⟨μ, hμ⟩ := B x hx
    have K : ∀ n, ψ n = 0 → H n = μ • ι n := fun n hn => by
      by_cases n0 : n = 0
      · rw [n0, map_zero, map_zero, smul_zero]
      obtain ⟨a, ha⟩ := B (x + n) (by rwa [map_add, hn, add_zero])
      obtain ⟨b, hb⟩ := B (x + (2 : ℂ) • n) (by rwa [map_add, map_smul, hn, smul_zero, add_zero])
      rw [map_add, map_add, hμ] at ha
      rw [map_add, map_add, map_smul, map_smul, hμ] at hb
      have ha' : H n = (a - μ) • ι x + a • ι n := by rw [sub_smul, sub_add_eq_add_sub, ← smul_add, ← ha]; abel
      have two : ι ((2 * (a - μ) - (b - μ)) • x + (2 * a - 2 * b) • n) = 0 := by
        rw [ha'] at hb
        rw [map_add, map_smul, map_smul]
        have : (μ • ι x + (2 : ℂ) • ((a - μ) • ι x + a • ι n)) - b • (ι x + (2 : ℂ) • ι n) = 0 := sub_eq_zero.mpr hb
        rw [← this]; module
      have two := (map_eq_zero_iff ι ι.injective).mp two
      have s : 2 * (a - μ) - (b - μ) = 0 := by
        have := congrArg ψ two
        rw [map_add, map_smul, map_smul, hn, smul_zero, add_zero, map_zero, smul_eq_mul] at this
        exact (mul_eq_zero.mp this).resolve_right hx
      rw [s, zero_smul, zero_add] at two
      have t := (smul_eq_zero.mp two).resolve_right n0
      have am : a = μ := by linear_combination s - t / 2
      rw [ha', am, sub_self, zero_smul, zero_add]
    obtain ⟨z, hz⟩ := H0 μ
    apply hz
    have n : ψ (z - (ψ z / ψ x) • x) = 0 := by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hx, sub_self]
    have := K _ n
    rw [map_sub, map_smul, hμ, map_sub, map_smul, smul_sub, smul_comm μ, sub_left_inj] at this
    exact this
  refine ⟨fun c₀ => ?_, fun c₀ => ⟨c₁, line h₁ c₀⟩⟩
  have t : Tendsto (fun s : ℝ => fun i => c₀ i + (s : ℂ) • (c₁ i - c₀ i)) (𝓝[≠] 0) (𝓝 c₀) := by
    have : Continuous fun s : ℝ => fun i => c₀ i + (s : ℂ) • (c₁ i - c₀ i) := by fun_prop
    have := this.tendsto 0
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto t ?_
  have fin := (line h₁ c₀).subset (Set.diff_subset (t := {0}))
  have : ({s : ℝ | ¬Sees ι H ψ fun i => c₀ i + (s : ℂ) • (c₁ i - c₀ i)} \ {0})ᶜ ∈ 𝓝 (0 : ℝ) := fin.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with s h₂ h₃
  by_contra q
  exact h₂ ⟨q, h₃⟩

#print axioms turn_map
#print axioms means
#print axioms line
#print axioms found
#print axioms endless
end Boundless
