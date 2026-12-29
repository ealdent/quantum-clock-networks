import Almost
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct

/- In which universes with finitely many states does time pass at all? The answer is exact: if and only if the energy operator has more than one other level, seen from the state of the universe. -/
namespace Passes
open Matrix Almost
open scoped ComplexOrder

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m] {H : Matrix n n ℂ} {Ψ : n → ℂ}

theorem in_range (c : Matrix n m ℂ) (a : m → ℂ) : ask c cᴴ *ᵥ (c *ᵥ a) = (cᴴ * c).det • (c *ᵥ a) := by
  unfold ask
  rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, smul_mulVec]

theorem off_range (c : Matrix n m ℂ) {v : n → ℂ} (h : cᴴ *ᵥ v = 0) : ask c cᴴ *ᵥ v = 0 := by
  unfold ask; rw [← mulVec_mulVec, h, mulVec_zero]

/-- The question itself: the projection on the columns of `c`. -/
noncomputable def question (c : Matrix n m ℂ) : Matrix n n ℂ := ((cᴴ * c).det)⁻¹ • ask c cᴴ

/-- **What `Sees` says.** `question c` is a yes/no question that says yes to the columns of `c`. It sees change if and only if the averaged energy `E H E` turns the state `E Ψ` of the rest into something that is
    not a multiple of it. By Schrödinger's equation for the rest this is the condition for a history in which something happens. -/
theorem means (c : Matrix n m ℂ) (d : (cᴴ * c).det ≠ 0) :
    question c * question c = question c ∧ (question c)ᴴ = question c ∧ question c * c = c ∧
      (Sees H Ψ c ↔ ¬∃ k : ℂ, question c *ᵥ (H *ᵥ (question c *ᵥ Ψ)) = k • (question c *ᵥ Ψ)) := by
  have tw : question c * c = c := by
    unfold question ask
    rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ d, one_smul]
  have sd : star (cᴴ * c).det = (cᴴ * c).det := by rw [← det_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  refine ⟨?_, ?_, tw, ?_⟩
  · have : question c = c * (((cᴴ * c).det)⁻¹ • ((cᴴ * c).adjugate * cᴴ)) := by unfold question ask; rw [Matrix.mul_smul, Matrix.mul_assoc]
    conv_lhs => rw [this, ← Matrix.mul_assoc, ← this, tw]
    exact this.symm
  · unfold question ask
    rw [conjTranspose_smul, star_inv₀, sd, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, adjugate_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  · set δ := (cᴴ * c).det with hδ
    have r : rest c cᴴ Ψ = δ • (question c *ᵥ Ψ) := by unfold question rest; rw [smul_mulVec, smul_smul, mul_inv_cancel₀ d, one_smul]
    have s : rate H c cᴴ Ψ = (δ * δ) • (question c *ᵥ (H *ᵥ (question c *ᵥ Ψ))) := by
      unfold rate; rw [r, mulVec_smul, mulVec_smul]
      unfold question; rw [smul_mulVec (_) (ask c cᴴ) (H *ᵥ _), smul_smul, ← hδ, mul_assoc, mul_inv_cancel₀ d, mul_one]
    set a := question c *ᵥ Ψ
    set b := question c *ᵥ (H *ᵥ a)
    have t : ∀ i j, turn H c cᴴ Ψ i j = δ * δ * δ * (a i * b j - a j * b i) := fun i j => by
      unfold turn; rw [r, s]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have d3 : δ * δ * δ ≠ 0 := mul_ne_zero (mul_ne_zero d d) d
    constructor
    · rintro ⟨-, i, j, h⟩ ⟨k, hk⟩
      apply h
      rw [t, hk]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    · intro h
      refine ⟨d, ?_⟩
      by_contra q
      push_neg at q
      apply h
      have q' : ∀ i j, a i * b j = a j * b i := fun i j => by
        have := q i j
        rw [t] at this
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left d3)
      by_cases z : a = 0
      · exact ⟨0, by show b = _; simp only [b, z, mulVec_zero, smul_zero]⟩
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp z
        refine ⟨b i / a i, funext fun j => ?_⟩
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, q' i j, mul_comm]

/-- **If the energy has one other level only, no question sees change.** Let `H` multiply every state at right angles to `Ψ` by a number. Then the rest is always in the same state. -/
theorem none (hΨ : H *ᵥ Ψ = 0) (one : ∀ z : n → ℂ, star Ψ ⬝ᵥ z = 0 → ∃ l : ℂ, H *ᵥ z = l • z) (c : Matrix n m ℂ) : ¬Sees H Ψ c := by
  rintro ⟨-, i, j, t⟩
  apply t
  by_cases P : Ψ = 0
  · subst P; simp [turn, rest, rate]
  have N : star Ψ ⬝ᵥ Ψ ≠ 0 := by rwa [Ne, dotProduct_star_self_eq_zero]
  -- The state of the rest is a part of `Ψ` and a part at right angles to it.
  let x := rest c cᴴ Ψ
  let α : ℂ := (star Ψ ⬝ᵥ x) / (star Ψ ⬝ᵥ Ψ)
  obtain ⟨l, hl⟩ := one (x - α • Ψ) (by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ N, sub_self])
  rw [mulVec_sub, mulVec_smul, hΨ, smul_zero, sub_zero] at hl
  have xr : ask c cᴴ *ᵥ x = (cᴴ * c).det • x := by
    have : x = c *ᵥ (((cᴴ * c).adjugate * cᴴ) *ᵥ Ψ) := by simp only [x, rest, ask, mulVec_mulVec, Matrix.mul_assoc]
    rw [this, in_range]
  have e : rate H c cᴴ Ψ = (l * ((cᴴ * c).det - α)) • x := by
    show ask c cᴴ *ᵥ (H *ᵥ x) = _
    rw [hl, mulVec_smul, mulVec_sub, mulVec_smul, xr, show ask c cᴴ *ᵥ Ψ = x from rfl, ← sub_smul, smul_smul]
  unfold turn
  rw [e]
  simp only [Pi.smul_apply, smul_eq_mul]
  show x i * _ - x j * _ = 0
  ring

/-- A family of independent states can be made longer as long as there is room. -/
theorem longer {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {x y : W} (ind : LinearIndependent ℂ ![x, y]) (k : ℕ) (room : k + 2 ≤ Module.finrank ℂ W) :
    ∃ v : Fin (k + 2) → W, LinearIndependent ℂ v ∧ v 0 = x ∧ v 1 = y := by
  induction k with
  | zero => exact ⟨![x, y], ind, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨v, hv, h0, h1⟩ := ih (by omega)
    obtain ⟨u, hu⟩ := exists_linearIndependent_snoc_of_lt_finrank hv (by omega)
    refine ⟨Fin.snoc v u, hu, ?_, ?_⟩
    · rw [← h0]; exact Fin.snoc_castSucc (α := fun _ => W) u v 0
    · rw [← h1]; exact Fin.snoc_castSucc (α := fun _ => W) u v 1

/-- **Otherwise some question sees change**, for every number of "yes" states from two up to one less than all. -/
theorem some (herm : Hᴴ = H) (hΨ : H *ᵥ Ψ = 0) (P : Ψ ≠ 0) {z : n → ℂ} (oz : star Ψ ⬝ᵥ z = 0) (two : ∀ l : ℂ, H *ᵥ z ≠ l • z) (m2 : 2 ≤ Fintype.card m) (mn : Fintype.card m < Fintype.card n) :
    ∃ c : Matrix n m ℂ, Sees H Ψ c := by
  have flip : ∀ a b : n → ℂ, star (star a ⬝ᵥ b) = star b ⬝ᵥ a := fun a b => by simp [dotProduct, mul_comm]
  have N0 : star Ψ ⬝ᵥ Ψ ≠ 0 := by rwa [Ne, dotProduct_star_self_eq_zero]
  have z0 : z ≠ 0 := by rintro rfl; exact two 0 (by simp)
  have Z0 : star z ⬝ᵥ z ≠ 0 := by rwa [Ne, dotProduct_star_self_eq_zero]
  have oz' : star z ⬝ᵥ Ψ = 0 := by rw [← flip, oz, star_zero]
  set N : ℂ := star Ψ ⬝ᵥ Ψ with hN
  set Z : ℂ := star z ⬝ᵥ z with hZ
  have sN : star N = N := flip _ _
  have sZ : star Z = Z := flip _ _
  -- The state of the rest will be `x`, up to a factor. The question answers no to `g`. The rest will change in the direction `y`.
  let x : n → ℂ := Ψ + z
  let g : n → ℂ := Z • Ψ - N • z
  let μ : ℂ := (star z ⬝ᵥ (H *ᵥ z)) / Z
  let y : n → ℂ := H *ᵥ z - μ • z
  have xx : star x ⬝ᵥ x = N + Z := by simp only [x, star_add, add_dotProduct, dotProduct_add, oz, oz', ← hN, ← hZ]; ring
  have x0 : x ≠ 0 := fun e => N0 (by
    have : star Ψ ⬝ᵥ x = N := by simp only [x, dotProduct_add, oz, ← hN, add_zero]
    rw [← this, e, dotProduct_zero])
  have NZ : N + Z ≠ 0 := by rw [← xx]; rwa [Ne, dotProduct_star_self_eq_zero]
  have Ψy : star Ψ ⬝ᵥ y = 0 := by
    have : star Ψ ⬝ᵥ (H *ᵥ z) = 0 := by
      rw [dotProduct_mulVec, ← herm, ← star_mulVec, hΨ, star_zero, zero_dotProduct]
    simp only [y, dotProduct_sub, dotProduct_smul, this, oz, smul_zero, sub_zero]
  have zy : star z ⬝ᵥ y = 0 := by simp only [y, dotProduct_sub, dotProduct_smul, ← hZ, μ, smul_eq_mul]; rw [div_mul_cancel₀ _ Z0, sub_self]
  have xy : star x ⬝ᵥ y = 0 := by simp only [x, star_add, add_dotProduct, Ψy, zy, add_zero]
  have yx : star y ⬝ᵥ x = 0 := by rw [← flip, xy, star_zero]
  have y0 : y ≠ 0 := fun e => two μ (sub_eq_zero.mp e)
  have Y0 : star y ⬝ᵥ y ≠ 0 := by rwa [Ne, dotProduct_star_self_eq_zero]
  have gx : star g ⬝ᵥ x = 0 := by
    simp only [g, x, star_sub, star_smul, sN, sZ, sub_dotProduct, smul_dotProduct, dotProduct_add, oz, oz', ← hN, ← hZ, smul_eq_mul]; ring
  have gy : star g ⬝ᵥ y = 0 := by simp only [g, star_sub, star_smul, sub_dotProduct, smul_dotProduct, Ψy, zy, smul_zero, sub_zero]
  -- There is room for the question at right angles to `g`.
  let ℓ : (n → ℂ) →ₗ[ℂ] ℂ := { toFun := fun w => star g ⬝ᵥ w, map_add' := fun a b => dotProduct_add _ _ _, map_smul' := fun a b => dotProduct_smul _ _ _ }
  have room : Fintype.card m ≤ Module.finrank ℂ (LinearMap.ker ℓ) := by
    have a := LinearMap.finrank_range_add_finrank_ker ℓ
    have b : Module.finrank ℂ (LinearMap.range ℓ) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
    rw [Module.finrank_fintype_fun_eq_card] at a
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' m2
  let x' : LinearMap.ker ℓ := ⟨x, gx⟩
  let y' : LinearMap.ker ℓ := ⟨y, gy⟩
  have ind : LinearIndependent ℂ ![x', y'] := by
    rw [LinearIndependent.pair_iff]
    intro a b e
    have e' : a • x + b • y = 0 := congrArg Subtype.val e
    constructor
    · have := congrArg (fun w => star x ⬝ᵥ w) e'
      simp only [dotProduct_add, dotProduct_smul, xy, xx, dotProduct_zero, smul_eq_mul, mul_zero, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right NZ
    · have := congrArg (fun w => star y ⬝ᵥ w) e'
      simp only [dotProduct_add, dotProduct_smul, yx, dotProduct_zero, smul_eq_mul, mul_zero, zero_add] at this
      exact (mul_eq_zero.mp this).resolve_right Y0
  obtain ⟨v, hv, v0, v1⟩ := longer ind k (by rw [← hk]; exact room)
  let e : m ≃ Fin (k + 2) := Fintype.equivFinOfCardEq hk
  let c : Matrix n m ℂ := Matrix.of fun i j => (v (e j) : n → ℂ) i
  have col : ∀ j, c *ᵥ Pi.single j 1 = (v (e j) : n → ℂ) := fun j => by funext i; simp [c]
  have cx : c *ᵥ Pi.single (e.symm 0) 1 = x := by rw [col, e.apply_symm_apply, v0]
  have cy : c *ᵥ Pi.single (e.symm 1) 1 = y := by rw [col, e.apply_symm_apply, v1]
  have cg : cᴴ *ᵥ g = 0 := funext fun j => by
    have : star g ⬝ᵥ (v (e j) : n → ℂ) = 0 := (v (e j)).2
    have := congrArg star this
    rw [flip, star_zero] at this
    exact this
  have D0 : (cᴴ * c).det ≠ 0 := fun d => by
    obtain ⟨a, a0, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr d
    have ca : c *ᵥ a = 0 := by
      have : star (c *ᵥ a) ⬝ᵥ (c *ᵥ a) = 0 := by rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ha, dotProduct_zero]
      rwa [dotProduct_star_self_eq_zero] at this
    have li : LinearIndependent ℂ fun j => (v (e j) : n → ℂ) := (hv.map' (LinearMap.ker ℓ).subtype (Submodule.ker_subtype _)).comp e e.injective
    have : ∑ j, a j • (v (e j) : n → ℂ) = 0 := by
      rw [← ca]; funext i; simp [mulVec, dotProduct, c, mul_comm]
    exact a0 (funext fun j => Fintype.linearIndependent_iff.mp li a this j)
  set d := (cᴴ * c).det with hd
  have ax : ask c cᴴ *ᵥ x = d • x := by rw [← cx, in_range]
  have ay : ask c cᴴ *ᵥ y = d • y := by rw [← cy, in_range]
  have ag : ask c cᴴ *ᵥ g = 0 := off_range c cg
  have eΨ : Ψ = (N + Z)⁻¹ • (N • x + g) := by
    rw [eq_inv_smul_iff₀ NZ]; simp only [x, g]; module
  have ez : z = (N + Z)⁻¹ • (Z • x - g) := by
    rw [eq_inv_smul_iff₀ NZ]; simp only [x, g]; module
  have aΨ : rest c cᴴ Ψ = ((N + Z)⁻¹ * N * d) • x := by
    unfold rest
    conv_lhs => rw [eΨ]
    rw [mulVec_smul, mulVec_add, mulVec_smul, ax, ag, add_zero, smul_smul, smul_smul, mul_assoc]
  have az : ask c cᴴ *ᵥ z = ((N + Z)⁻¹ * Z * d) • x := by
    conv_lhs => rw [ez]
    rw [mulVec_smul, mulVec_sub, mulVec_smul, ax, ag, sub_zero, smul_smul, smul_smul, mul_assoc]
  have Hz : H *ᵥ z = y + μ • z := by simp only [y, sub_add_cancel]
  let ρ : ℂ := (N + Z)⁻¹ * N * d
  have ρ0 : ρ ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero NZ) N0) D0
  let u : n → ℂ := d • y + (μ * ((N + Z)⁻¹ * Z * d)) • x
  have ra : rate H c cᴴ Ψ = ρ • u := by
    unfold rate
    rw [aΨ, mulVec_smul, mulVec_smul]
    congr 1
    rw [show H *ᵥ x = H *ᵥ z from by simp only [x, mulVec_add, hΨ, zero_add], Hz, mulVec_add, mulVec_smul, ay, az, smul_smul]
  refine ⟨c, D0, ?_⟩
  by_contra q
  push_neg at q
  have q' : ∀ i j, x i * u j = x j * u i := fun i j => by
    have := q i j
    unfold turn at this
    rw [aΨ, ra] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have : ρ * ρ * (x i * u j - x j * u i) = 0 := by rw [← this]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero ρ0 ρ0))
  have yu : star y ⬝ᵥ u = d * (star y ⬝ᵥ y) := by simp only [u, dotProduct_add, dotProduct_smul, yx, smul_eq_mul, mul_zero, add_zero]
  apply x0
  funext i
  have : x i * (star y ⬝ᵥ u) = (star y ⬝ᵥ x) * u i := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm, q' i j]; ring
  rw [yx, zero_mul, yu] at this
  exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero D0 Y0)

/-- **Time passes for almost every question, or for none.** Let the universe have finitely many states, and let `Ψ` have the energy zero. For questions with at least two "yes" states that leave out at least two
    states or one: either the energy has one other level only, seen from `Ψ`, and then no question sees change, or the questions that see change are open and dense. -/
theorem dichotomy (herm : Hᴴ = H) (hΨ : H *ᵥ Ψ = 0) (P : Ψ ≠ 0) (m2 : 2 ≤ Fintype.card m) (mn : Fintype.card m < Fintype.card n) :
    ((∀ z : n → ℂ, star Ψ ⬝ᵥ z = 0 → ∃ l : ℂ, H *ᵥ z = l • z) ∧ ∀ c : Matrix n m ℂ, ¬Sees H Ψ c) ∨ (IsOpen {c : Matrix n m ℂ | Sees H Ψ c} ∧ Dense {c : Matrix n m ℂ | Sees H Ψ c}) := by
  by_cases one : ∀ z : n → ℂ, star Ψ ⬝ᵥ z = 0 → ∃ l : ℂ, H *ᵥ z = l • z
  · exact Or.inl ⟨one, none hΨ one⟩
  · push_neg at one
    obtain ⟨z, oz, two⟩ := one
    obtain ⟨c, hc⟩ := some (m := m) herm hΨ P oz two m2 mn
    exact Or.inr (almost hc)

#print axioms means
#print axioms none
#print axioms some
#print axioms dichotomy
end Passes
