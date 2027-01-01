import Placegravity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.ZMod.Basic

/- **One lattice form of all four constraints of general relativity.**

`Placegravity` shows that the equation of one place is of the kind of `Anytime.any_time`, for any curvature term and any equation with one slope. Here one form of both is written out on a lattice. No function is left free except the order of the factors and the content.

The lattice is a set of places `X` with a step `go c : X ≃ X` in each of the three directions and a spacing `ε`. The slope of a function of the place is the central difference `D`. A torus is an instance (`torus`).

**What is defined.** The inverse metric (`inv`), the Christoffel symbols with central differences of the metric (`chris`), the Ricci tensor with central differences of the Christoffel symbols (`ricci`), and the curvature `R = ∑ g^ab R_ab` (`curv`). The momentum constraint `-2 ∑ D_b (g_ac π^bc) + ∑ (D_a g_bc) π^bc` at each place in each direction (`push`), and the shift `β` with `push = 2 ∑ β p` (`beta`). The family `laws` of the four constraints of every place.

**What is proved.**
1. The curvature on the lattice is smooth in `U`, to every order (`curv_smooth`). So the equation of a place with the potential `-√g (R - 2Λ)` is `Strongweak.Fine` in `U` (`curv_fine`).
2. The momentum constraint is linear in the momenta (`push_sum`, `push_beta`). Its shift is smooth everywhere (`beta_smooth`), it is `Fine` (`beta_fine`), and Hamilton's function of its law is the momentum constraint itself (`beta_ham`).
3. All constraints are smooth laws in `U` (`laws_smooth`). Their Hamilton functions are `(1/√g) (tr (π g π g) - (tr π g)² / 2) - √g (R - 2Λ)` (`laws_ham_place`) and `push` (`laws_ham_push`).
4. A metric that is the same at all places has the curvature zero, and its momentum constraint is `-2 ∑ D_b (g_ac π^bc)` (`curv_same`, `push_same`).
5. The limit of a small spacing. Take `ℝ³` for the set of places, with the neighbours `x ± ε e_c` (`step`), and a metric field with two continuous slopes that is positive everywhere. Then at every point the Christoffel symbols, the Ricci tensor and the curvature on the lattice tend to those of the field as `ε` goes to zero (`chris_limit`, `ricci_limit`, `curv_limit`). The momentum constraint tends to `-2 ∂_b (g_ac π^bc) + (∂_a g_bc) π^bc` (`push_limit`). On the way: a central difference is a slope at a point between the two places (`D_mean`), a central difference of a central difference tends to the second slope (`D_twice`), and the order of two slopes does not count (`del_comm`).

**What this does not show.** The constraints of this lattice do not close: the bracket of two of them is not a sum of them. So it is not shown that a state other than zero solves them all, and nothing here says that there is one. Other forms on a lattice are possible and as good as this one: other differences, another place for the factors `g` in the momentum constraint, or Regge's form. This one is chosen because it is short. It has a fault: central differences do not see a metric that changes between two values from each place to the next, and give it the curvature zero (`curv_blind`). The curvature at a place uses the metric up to two steps away.

The limit of a small spacing is a limit of the formulas at one point of a fixed smooth field, with `ℝ³` as the set of places. No rate is given. It is not a limit of the theorem on time: the bound of `any_time` depends on the number of heavy variables, and no limit of fine lattices is taken for it. The curvature of the field (`scalar`) is the usual formula with slopes. It is not compared in this file with a known curved space. The order of the factors and the content remain free, and the energy of the content is a bounded operator. -/
namespace Latticegravity
open scoped InnerProductSpace
open Set Function Filter Topology Anylaw Strongweak Anyhistory Placegravity

variable {X : Type*}

/-! ### Part A. The lattice, the inverse metric and the curvature -/

/-- **The central difference** of `f` at the place `x` in the direction `c`. `go c` is the step to the next place in the direction `c`, and `ε` is the spacing. -/
noncomputable def D (go : Fin 3 → X ≃ X) (ε : ℝ) (c : Fin 3) (f : X → ℝ) (x : X) : ℝ := (f (go c x) - f ((go c).symm x)) / (2 * ε)

theorem D_add (go : Fin 3 → X ≃ X) (ε : ℝ) (c : Fin 3) (f g : X → ℝ) (x : X) : D go ε c (fun y => f y + g y) x = D go ε c f x + D go ε c g x := by
  unfold D
  ring

theorem D_sub (go : Fin 3 → X ≃ X) (ε : ℝ) (c : Fin 3) (f g : X → ℝ) (x : X) : D go ε c (fun y => f y - g y) x = D go ε c f x - D go ε c g x := by
  unfold D
  ring

theorem D_sum (go : Fin 3 → X ≃ X) (ε : ℝ) (c : Fin 3) (f : Fin 3 → X → ℝ) (x : X) : D go ε c (fun y => ∑ d, f d y) x = ∑ d, D go ε c (f d) x := by
  unfold D
  simp only [Fin.sum_univ_three]
  ring

theorem D_const (go : Fin 3 → X ≃ X) (ε : ℝ) (c : Fin 3) (t : ℝ) (x : X) : D go ε c (fun _ => t) x = 0 := by
  unfold D
  rw [sub_self, zero_div]

theorem D_mul (go : Fin 3 → X ≃ X) (ε : ℝ) (c : Fin 3) (t : ℝ) (f : X → ℝ) (x : X) : D go ε c (fun y => t * f y) x = t * D go ε c f x := by
  unfold D
  ring

/-- **A torus** with `N` places in each direction is a lattice: the step in the direction `c` adds one to the coordinate `c`, modulo `N`. -/
def torus (N : ℕ) (c : Fin 3) : (Fin 3 → ZMod N) ≃ (Fin 3 → ZMod N) := Equiv.addRight (Pi.single c 1)

/-- The steps of the torus commute. -/
theorem torus_comm (N : ℕ) (c e : Fin 3) (x : Fin 3 → ZMod N) : torus N c (torus N e x) = torus N e (torus N c x) := by
  simp only [torus, Equiv.coe_addRight]
  exact add_right_comm _ _ _

/-- **The inverse metric** `g^ab` at the place `x`. -/
noncomputable def inv (q : X × Pair → ℝ) (x : X) : Matrix (Fin 3) (Fin 3) ℝ := (met q x)⁻¹

/-- The matrix of the cofactors, turned over: `g⁻¹ = cof g / det g`. The directions count modulo three. -/
def cof (g : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b => g (b + 1) (a + 1) * g (b + 2) (a + 2) - g (b + 1) (a + 2) * g (b + 2) (a + 1)

theorem cof_apply (g : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) : cof g a b = g (b + 1) (a + 1) * g (b + 2) (a + 2) - g (b + 1) (a + 2) * g (b + 2) (a + 1) := rfl

/-- The inverse of a matrix with three rows is the matrix of the cofactors divided by the determinant. -/
theorem inv_cof {g : Matrix (Fin 3) (Fin 3) ℝ} (h : g.det ≠ 0) : g⁻¹ = g.det⁻¹ • cof g := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul]
  have e : cof g * g = g.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three, cof_apply, Matrix.det_fin_three] <;> ring
  rw [e, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- **The Christoffel symbols** `Γ^c_ab` at the place `x`, with central differences of the metric for its slopes. -/
noncomputable def chris (go : Fin 3 → X ≃ X) (ε : ℝ) (q : X × Pair → ℝ) (x : X) (c a b : Fin 3) : ℝ :=
  1 / 2 * ∑ d, inv q x c d * (D go ε a (fun y => met q y d b) x + D go ε b (fun y => met q y d a) x - D go ε d (fun y => met q y a b) x)

/-- **The Ricci tensor** `R_ab = ∂_c Γ^c_ab - ∂_b Γ^c_ac + Γ^c_cd Γ^d_ab - Γ^c_bd Γ^d_ac` at the place `x`, with central differences of the Christoffel symbols for their slopes. -/
noncomputable def ricci (go : Fin 3 → X ≃ X) (ε : ℝ) (q : X × Pair → ℝ) (x : X) (a b : Fin 3) : ℝ :=
  ∑ c, (D go ε c (fun y => chris go ε q y c a b) x - D go ε b (fun y => chris go ε q y c a c) x)
    + ∑ c, ∑ d, (chris go ε q x c c d * chris go ε q x d a b - chris go ε q x c b d * chris go ε q x d a c)

/-- **The curvature of space at the place `x`**: `R = ∑ g^ab R_ab`. -/
noncomputable def curv (go : Fin 3 → X ≃ X) (ε : ℝ) (q : X × Pair → ℝ) (x : X) : ℝ := ∑ a, ∑ b, inv q x a b * ricci go ε q x a b

section
variable [Fintype X]

/-- The central difference of functions that are smooth in the heavy variables is smooth. -/
theorem D_smooth {m : WithTop ℕ∞} {S : Set (X × Pair → ℝ)} (go : Fin 3 → X ≃ X) (ε : ℝ) (c : Fin 3) {f : (X × Pair → ℝ) → X → ℝ} (hf : ∀ y, ContDiffOn ℝ m (fun q => f q y) S) (x : X) :
    ContDiffOn ℝ m (fun q => D go ε c (f q) x) S := ((hf _).sub (hf _)).div_const _

/-- The inverse metric is smooth in `U`. -/
theorem inv_smooth {m : WithTop ℕ∞} (x : X) (a b : Fin 3) : ContDiffOn ℝ m (fun q : X × Pair → ℝ => inv q x a b) (U X) := by
  have c : ContDiff ℝ m fun q : X × Pair → ℝ => cof (met q x) a b := by
    simp only [cof_apply, met_apply]
    fun_prop
  refine (((det_smooth x).contDiffOn.inv fun q hq => (det_pos hq x).ne').mul c.contDiffOn).congr fun q hq => ?_
  rw [inv, inv_cof (det_pos hq x).ne']
  rfl

/-- The Christoffel symbols are smooth in `U`. -/
theorem chris_smooth {m : WithTop ℕ∞} (go : Fin 3 → X ≃ X) (ε : ℝ) (x : X) (c a b : Fin 3) : ContDiffOn ℝ m (fun q : X × Pair → ℝ => chris go ε q x c a b) (U X) :=
  contDiffOn_const.mul (ContDiffOn.sum fun d _ => (inv_smooth x c d).mul
    (((D_smooth go ε a (f := fun q y => met q y d b) (fun y => (entry_smooth y d b).contDiffOn) x).add (D_smooth go ε b (f := fun q y => met q y d a) (fun y => (entry_smooth y d a).contDiffOn) x)).sub
      (D_smooth go ε d (f := fun q y => met q y a b) (fun y => (entry_smooth y a b).contDiffOn) x)))

/-- The Ricci tensor is smooth in `U`. -/
theorem ricci_smooth {m : WithTop ℕ∞} (go : Fin 3 → X ≃ X) (ε : ℝ) (x : X) (a b : Fin 3) : ContDiffOn ℝ m (fun q : X × Pair → ℝ => ricci go ε q x a b) (U X) :=
  (ContDiffOn.sum fun c _ => (D_smooth go ε c (f := fun q y => chris go ε q y c a b) (fun y => chris_smooth go ε y c a b) x).sub (D_smooth go ε b (f := fun q y => chris go ε q y c a c) (fun y => chris_smooth go ε y c a c) x)).add
    (ContDiffOn.sum fun c _ => ContDiffOn.sum fun d _ => ((chris_smooth go ε x c c d).mul (chris_smooth go ε x d a b)).sub ((chris_smooth go ε x c b d).mul (chris_smooth go ε x d a c)))

/-- **The curvature on the lattice is smooth in `U`**, to every order. So `Placegravity.place_fine` and `Placegravity.place_ham` hold with it. -/
theorem curv_smooth {m : WithTop ℕ∞} (go : Fin 3 → X ≃ X) (ε : ℝ) (x : X) : ContDiffOn ℝ m (fun q : X × Pair → ℝ => curv go ε q x) (U X) :=
  ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => (inv_smooth x a b).mul (ricci_smooth go ε x a b)

end

/-! ### Part B. The momentum constraints -/

/-- **The momentum constraint** at the place `x` in the direction `a`. In the continuum it is `-2 ∇_b π_a^b = -2 ∂_b (g_ac π^bc) + (∂_a g_bc) π^bc`. Here the slopes are central differences. -/
noncomputable def push (go : Fin 3 → X ≃ X) (ε : ℝ) (q p : X × Pair → ℝ) (x : X) (a : Fin 3) : ℝ :=
  -2 * ∑ b, D go ε b (fun y => ∑ c, met q y a c * momat p y b c) x + ∑ b, ∑ c, D go ε a (fun y => met q y b c) x * momat p x b c

theorem momat_add (p p' : X × Pair → ℝ) (y : X) (b c : Fin 3) : momat (p + p') y b c = momat p y b c + momat p' y b c := by
  simp only [momat, mom_apply, Pi.add_apply]
  split_ifs <;> ring

theorem momat_smul (t : ℝ) (p : X × Pair → ℝ) (y : X) (b c : Fin 3) : momat (t • p) y b c = t * momat p y b c := by
  simp only [momat, mom_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem push_add (go : Fin 3 → X ≃ X) (ε : ℝ) (q p p' : X × Pair → ℝ) (x : X) (a : Fin 3) : push go ε q (p + p') x a = push go ε q p x a + push go ε q p' x a := by
  simp only [push, momat_add, mul_add, Finset.sum_add_distrib, D_add]
  ring

theorem push_smul (go : Fin 3 → X ≃ X) (ε : ℝ) (q : X × Pair → ℝ) (t : ℝ) (p : X × Pair → ℝ) (x : X) (a : Fin 3) : push go ε q (t • p) x a = t * push go ε q p x a := by
  simp only [push, momat_smul, mul_left_comm _ t, ← Finset.mul_sum, D_mul]
  ring

section
variable [Fintype X] [DecidableEq X]

/-- The momentum constraint is linear in the momenta. -/
theorem push_sum (go : Fin 3 → X ≃ X) (ε : ℝ) (q p : X × Pair → ℝ) (x : X) (a : Fin 3) : push go ε q p x a = ∑ i, p i * push go ε q (Pi.single i 1) x a := by
  let L : (X × Pair → ℝ) →ₗ[ℝ] ℝ := { toFun := fun p => push go ε q p x a, map_add' := fun p p' => push_add go ε q p p' x a, map_smul' := fun t p => push_smul go ε q t p x a }
  have e := LinearMap.pi_apply_eq_sum_univ L p
  have s : ∀ i : X × Pair, (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := fun i => funext fun j => by rw [Pi.single_apply]; simp only [eq_comm]
  simp only [s] at e
  exact e

/-- **The shift that belongs to the momentum constraint** at the place `z.1` in the direction `z.2`: the momentum constraint is `2 ∑ β p`. -/
noncomputable def beta (go : Fin 3 → X ≃ X) (ε : ℝ) (z : X × Fin 3) (q : X × Pair → ℝ) (i : X × Pair) : ℝ := push go ε q (Pi.single i 1) z.1 z.2 / 2

theorem push_beta (go : Fin 3 → X ≃ X) (ε : ℝ) (q p : X × Pair → ℝ) (x : X) (a : Fin 3) : push go ε q p x a = 2 * ∑ i, beta go ε (x, a) q i * p i := by
  rw [push_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [beta]; ring

/-- The shift of the momentum constraint is smooth everywhere: it is linear in the metric. -/
theorem beta_smooth {m : WithTop ℕ∞} (go : Fin 3 → X ≃ X) (ε : ℝ) (z : X × Fin 3) (i : X × Pair) : ContDiff ℝ m fun q : X × Pair → ℝ => beta go ε z q i := by
  simp only [beta, push, D, met_apply]
  fun_prop

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The momentum constraint on the lattice is of the kind of `Strongweak`.** `δ` belongs to the order of the factors and `μ` is the momentum of the content. -/
theorem beta_fine {S : Set (X × Pair → ℝ)} {n : ℕ} (go : Fin 3 → X ≃ X) (ε : ℝ) (z : X × Fin 3) {δ : (X × Pair → ℝ) → ℝ} {μ : (X × Pair → ℝ) → W →L[ℂ] W} (hδ : ContDiffOn ℝ (n + 1 : ℕ) δ S) (hμ : ContDiffOn ℝ (n + 1 : ℕ) μ S) :
    Fine S n (fun _ _ _ => 0) (beta go ε z) (fun _ _ => 0) (fun _ => 0) δ (fun _ => 0) μ := push_fine (fun i => (beta_smooth go ε z i).contDiffOn) hδ hμ

/-- **Hamilton's function of the momentum constraint** is the momentum constraint: `-2 ∑ D_b (g_ac π^bc) + ∑ (D_a g_bc) π^bc`. -/
theorem beta_ham (go : Fin 3 → X ≃ X) (ε : ℝ) (x : X) (a : Fin 3) (δ : (X × Pair → ℝ) → ℝ) (μ : (X × Pair → ℝ) → W →L[ℂ] W) (p q : X × Pair → ℝ) :
    ham (weak (fun _ _ _ => 0) (beta go ε (x, a)) (fun _ _ => 0) (fun _ => 0) δ (fun _ => 0) μ) p q = push go ε q p x a := by
  rw [push_ham, push_beta]

end

/-! ### Part C. Metrics with the curvature zero -/

section
variable (go : Fin 3 → X ≃ X) (ε : ℝ) {q : X × Pair → ℝ}

section
variable (alike : ∀ c y, met q (go c y) = met q ((go c).symm y))
include alike

theorem met_blind (c a b : Fin 3) (x : X) : D go ε c (fun y => met q y a b) x = 0 := by
  simp only [D, alike c x, sub_self, zero_div]

theorem chris_blind (x : X) (c a b : Fin 3) : chris go ε q x c a b = 0 := by
  simp only [chris, met_blind go ε alike, add_zero, sub_zero, mul_zero, Finset.sum_const_zero]

theorem ricci_blind (x : X) (a b : Fin 3) : ricci go ε q x a b = 0 := by
  simp only [ricci, chris_blind go ε alike, D_const, sub_self, mul_zero, Finset.sum_const_zero, add_zero]

/-- **What the central differences do not see.** If the metric has the same value at the two neighbours of every place in every direction, the curvature on the lattice is zero. This holds for a metric that is the same at all places, and also for one that changes between two values from each place to the next. -/
theorem curv_blind (x : X) : curv go ε q x = 0 := by
  simp only [curv, ricci_blind go ε alike, mul_zero, Finset.sum_const_zero]

/-- For such a metric the momentum constraint is `-2 ∑ D_b (g_ac π^bc)`. -/
theorem push_blind (p : X × Pair → ℝ) (x : X) (a : Fin 3) : push go ε q p x a = -2 * ∑ b, D go ε b (fun y => ∑ c, met q y a c * momat p y b c) x := by
  simp only [push, met_blind go ε alike, zero_mul, Finset.sum_const_zero, add_zero]

end

/-- **A metric that is the same at all places has the curvature zero.** -/
theorem curv_same (same : ∀ y z, met q y = met q z) (x : X) : curv go ε q x = 0 := curv_blind go ε (fun _ _ => same _ _) x

/-- For a metric that is the same at all places the momentum constraint is `-2 ∑ D_b (g_ac π^bc)`. -/
theorem push_same (same : ∀ y z, met q y = met q z) (p : X × Pair → ℝ) (x : X) (a : Fin 3) : push go ε q p x a = -2 * ∑ b, D go ε b (fun y => ∑ c, met q y a c * momat p y b c) x :=
  push_blind go ε (fun _ _ => same _ _) p x a

end

/-! ### Part D. All constraints as laws -/

section
variable [Fintype X] [DecidableEq X] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The four constraints of each place as laws.** `Sum.inl x` is the equation of the place `x` with DeWitt's metric and the potential `-√g (R - 2Λ)`, where `R` is the curvature on the lattice. `Sum.inr (x, c)` is the momentum constraint at `x` in the direction `c`. What is left free: the terms `a`, `r`, `d`, `δ` of the order of the factors, the energy `h` and the momentum `μ` of the content. -/
noncomputable def laws (go : Fin 3 → X ≃ X) (ε Λ : ℝ) (a : X → (X × Pair → ℝ) → X × Pair → ℝ) (r d : X → (X × Pair → ℝ) → ℝ) (h : X → (X × Pair → ℝ) → W →L[ℂ] W)
    (δ : X × Fin 3 → (X × Pair → ℝ) → ℝ) (μ : X × Fin 3 → (X × Pair → ℝ) → W →L[ℂ] W) : X ⊕ X × Fin 3 → Law (X × Pair) W
  | Sum.inl x => weak (dewitt x) (fun _ _ => 0) (a x) (r x) (d x) (pot Λ (fun q => curv go ε q x) x) (h x)
  | Sum.inr z => weak (fun _ _ _ => 0) (beta go ε z) (fun _ _ => 0) (fun _ => 0) (δ z) (fun _ => 0) (μ z)

variable {go : Fin 3 → X ≃ X} {ε Λ : ℝ} {a : X → (X × Pair → ℝ) → X × Pair → ℝ} {r d : X → (X × Pair → ℝ) → ℝ} {h : X → (X × Pair → ℝ) → W →L[ℂ] W} {δ : X × Fin 3 → (X × Pair → ℝ) → ℝ} {μ : X × Fin 3 → (X × Pair → ℝ) → W →L[ℂ] W}

/-- **The equation of a place with the curvature on the lattice is of the kind of `Strongweak`.** -/
theorem curv_fine (go : Fin 3 → X ≃ X) (ε : ℝ) (x : X) {n : ℕ} (Λ : ℝ) {a : (X × Pair → ℝ) → X × Pair → ℝ} {r d : (X × Pair → ℝ) → ℝ} {h : (X × Pair → ℝ) → W →L[ℂ] W}
    (ha : ∀ i, ContDiffOn ℝ (n + 2 : ℕ) (fun q => a q i) (U X)) (hr : ContDiffOn ℝ (n + 1 : ℕ) r (U X)) (hd : ContDiffOn ℝ (n + 1 : ℕ) d (U X)) (hh : ContDiffOn ℝ (n + 1 : ℕ) h (U X)) :
    Fine (U X) n (dewitt x) (fun _ _ => 0) a r d (pot Λ (fun q => curv go ε q x) x) h := place_fine x Λ (curv_smooth go ε x) (fun _ => contDiffOn_const) ha hr hd hh

/-- **All constraints are smooth laws in `U`.** -/
theorem laws_smooth {n : ℕ} (ha : ∀ x i, ContDiffOn ℝ (n + 2 : ℕ) (fun q => a x q i) (U X)) (hr : ∀ x, ContDiffOn ℝ (n + 1 : ℕ) (r x) (U X)) (hd : ∀ x, ContDiffOn ℝ (n + 1 : ℕ) (d x) (U X)) (hh : ∀ x, ContDiffOn ℝ (n + 1 : ℕ) (h x) (U X))
    (hδ : ∀ z, ContDiffOn ℝ (n + 1 : ℕ) (δ z) (U X)) (hμ : ∀ z, ContDiffOn ℝ (n + 1 : ℕ) (μ z) (U X)) : ∀ y, SmoothOn (U X) (laws go ε Λ a r d h δ μ y) n
  | Sum.inl x => weak_smooth U_open (curv_fine go ε x Λ (ha x) (hr x) (hd x) (hh x))
  | Sum.inr z => weak_smooth U_open (beta_fine go ε z (hδ z) (hμ z))

/-- **Hamilton's function of the equation of a place**: `(1/√g) (tr (π g π g) - (tr π g)² / 2) - √g (R - 2Λ)` with the curvature on the lattice. -/
theorem laws_ham_place (go : Fin 3 → X ≃ X) (ε Λ : ℝ) (a : X → (X × Pair → ℝ) → X × Pair → ℝ) (r d : X → (X × Pair → ℝ) → ℝ) (h : X → (X × Pair → ℝ) → W →L[ℂ] W) (δ : X × Fin 3 → (X × Pair → ℝ) → ℝ) (μ : X × Fin 3 → (X × Pair → ℝ) → W →L[ℂ] W) (x : X) (p q : X × Pair → ℝ) :
    ham (laws go ε Λ a r d h δ μ (Sum.inl x)) p q = (√(met q x).det)⁻¹ * ((momat p x * met q x * momat p x * met q x).trace - (momat p x * met q x).trace ^ 2 / 2) - √(met q x).det * (curv go ε q x - 2 * Λ) := by
  rw [laws, place_ham]
  simp

/-- **Hamilton's function of a momentum constraint**: `-2 ∑ D_b (g_ac π^bc) + ∑ (D_a g_bc) π^bc`. -/
theorem laws_ham_push (go : Fin 3 → X ≃ X) (ε Λ : ℝ) (a : X → (X × Pair → ℝ) → X × Pair → ℝ) (r d : X → (X × Pair → ℝ) → ℝ) (h : X → (X × Pair → ℝ) → W →L[ℂ] W) (δ : X × Fin 3 → (X × Pair → ℝ) → ℝ) (μ : X × Fin 3 → (X × Pair → ℝ) → W →L[ℂ] W) (x : X) (c : Fin 3) (p q : X × Pair → ℝ) :
    ham (laws go ε Λ a r d h δ μ (Sum.inr (x, c))) p q = push go ε q p x c := by
  rw [laws, beta_ham]

/-- The energy in the equation of a place is the energy of the content there, and in a momentum constraint it is the momentum of the content. -/
theorem laws_energy (go : Fin 3 → X ≃ X) (ε Λ : ℝ) (a : X → (X × Pair → ℝ) → X × Pair → ℝ) (r d : X → (X × Pair → ℝ) → ℝ) (h : X → (X × Pair → ℝ) → W →L[ℂ] W) (δ : X × Fin 3 → (X × Pair → ℝ) → ℝ) (μ : X × Fin 3 → (X × Pair → ℝ) → W →L[ℂ] W) (q : X × Pair → ℝ) :
    (∀ x, (laws go ε Λ a r d h δ μ (Sum.inl x)).energy q = h x q) ∧ ∀ z, (laws go ε Λ a r d h δ μ (Sum.inr z)).energy q = μ z q := ⟨fun _ => rfl, fun _ => rfl⟩

end

/-! ### Part E. The limit of a small spacing -/

local notation "ℝ³" => Fin 3 → ℝ

/-- The unit step in the direction `c`. -/
noncomputable def dir (c : Fin 3) : ℝ³ := Pi.single c 1

/-- The step of the length `ε` in the direction `c` in `ℝ³`. With it `ℝ³` itself is the set of places, and the neighbours of `x` are `x ± ε e_c`. -/
noncomputable def step (ε : ℝ) (c : Fin 3) : ℝ³ ≃ ℝ³ := Equiv.addRight (ε • dir c)

/-- The slope of `f` in the direction `c`. -/
noncomputable def del (c : Fin 3) (f : ℝ³ → ℝ) (x : ℝ³) : ℝ := fderiv ℝ f x (dir c)

theorem D_step (ε : ℝ) (c : Fin 3) (f : ℝ³ → ℝ) (x : ℝ³) : D (step ε) ε c f x = (f (x + ε • dir c) - f (x - ε • dir c)) / (2 * ε) := by
  simp [D, step, sub_eq_add_neg]

/-- A central difference is a slope at a point between the two places. -/
theorem D_mean {f : ℝ³ → ℝ} (hf : Differentiable ℝ f) (c : Fin 3) {ε : ℝ} (ε0 : ε ≠ 0) (y : ℝ³) : ∃ t : ℝ, |t| < |ε| ∧ D (step ε) ε c f y = del c f (y + t • dir c) := by
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (y + t • dir c)) (del c f (y + t • dir c)) t := fun t => by
    have l : HasDerivAt (fun t : ℝ => y + t • dir c) (dir c) t := by
      simpa using ((hasDerivAt_id t).smul_const (dir c)).const_add y
    exact (hf (y + t • dir c)).hasFDerivAt.comp_hasDerivAt t l
  have m : y + -ε • dir c = y - ε • dir c := by rw [neg_smul, sub_eq_add_neg]
  rw [D_step]
  rcases lt_or_gt_of_ne ε0 with neg | pos
  · obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => f (y + t • dir c)) _ (show ε < -ε by linarith) (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => d t)
    refine ⟨t, by rw [abs_of_neg neg]; exact abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩, ?_⟩
    rw [e, m]
    ring
  · obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => f (y + t • dir c)) _ (show -ε < ε by linarith) (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => d t)
    refine ⟨t, by rw [abs_of_pos pos]; exact abs_lt.mpr ht, ?_⟩
    rw [e, m]
    ring

/-- The slope of a function with one continuous slope is continuous. -/
theorem del_cont {f : ℝ³ → ℝ} (hf : ContDiff ℝ 1 f) (c : Fin 3) : Continuous (del c f) := (hf.continuous_fderiv le_rfl).clm_apply continuous_const

/-- **A central difference tends to the slope**, also if the place moves to `x` while the spacing goes to zero. -/
theorem D_near {f : ℝ³ → ℝ} (hf : ContDiff ℝ 1 f) (c : Fin 3) {y : ℝ → ℝ³} {x : ℝ³} (hy : Tendsto y (𝓝[≠] 0) (𝓝 x)) : Tendsto (fun ε => D (step ε) ε c f (y ε)) (𝓝[≠] 0) (𝓝 (del c f x)) := by
  choose! t ht using fun ε (ε0 : ε ≠ 0) => D_mean (hf.differentiable le_rfl) c ε0 (y ε)
  have t0 : Tendsto t (𝓝[≠] 0) (𝓝 0) := squeeze_zero_norm' (by filter_upwards [self_mem_nhdsWithin] with ε ε0 using (ht ε ε0).1.le) ((continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds)
  have z : Tendsto (fun ε => y ε + t ε • dir c) (𝓝[≠] 0) (𝓝 x) := by simpa using hy.add (t0.smul_const (dir c))
  refine (((del_cont hf c).tendsto x).comp z).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε ε0
  exact (ht ε ε0).2.symm

/-- **A central difference tends to the slope** at a place. -/
theorem D_limit {f : ℝ³ → ℝ} (hf : ContDiff ℝ 1 f) (c : Fin 3) (x : ℝ³) : Tendsto (fun ε => D (step ε) ε c f x) (𝓝[≠] 0) (𝓝 (del c f x)) := D_near hf c tendsto_const_nhds

theorem del_smooth {f : ℝ³ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (c : Fin 3) : ContDiff ℝ n (del c f) :=
  (hf.fderiv_right (m := n) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

theorem del_mul {u w : ℝ³ → ℝ} {x : ℝ³} (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) (c : Fin 3) : del c (fun y => u y * w y) x = del c u x * w x + u x * del c w x := by
  unfold del
  rw [show (fun y => u y * w y) = u * w from rfl, (hu.hasFDerivAt.mul hw.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- The central difference of a function is differentiable, and its slope is the central difference of the slope. -/
theorem D_diff {v : ℝ³ → ℝ} (hv : Differentiable ℝ v) (ε : ℝ) (a c : Fin 3) (y : ℝ³) : DifferentiableAt ℝ (fun y => D (step ε) ε a v y) y ∧ del c (fun y => D (step ε) ε a v y) y = D (step ε) ε a (del c v) y := by
  have h : ∀ w : ℝ³, HasFDerivAt (fun y => v (y + w)) (fderiv ℝ v (y + w)) y := fun w => by
    simpa using (hv (y + w)).hasFDerivAt.comp y ((hasFDerivAt_id y).add_const w)
  have k : HasFDerivAt (fun y => (2 * ε)⁻¹ * (v (y + ε • dir a) - v (y + -(ε • dir a)))) ((2 * ε)⁻¹ • (fderiv ℝ v (y + ε • dir a) - fderiv ℝ v (y + -(ε • dir a)))) y := ((h _).sub (h _)).const_mul _
  have e : (fun y => D (step ε) ε a v y) = fun y => (2 * ε)⁻¹ * (v (y + ε • dir a) - v (y + -(ε • dir a))) := funext fun y => by
    rw [D_step, sub_eq_add_neg y]
    ring
  rw [e]
  refine ⟨k.differentiableAt, ?_⟩
  rw [D_step]
  unfold del
  rw [k.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul, sub_eq_add_neg y]
  ring

/-- **A central difference of a central difference tends to the second slope**, also with a factor `u` between them. -/
theorem D_twice {u v : ℝ³ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (c a : Fin 3) (x : ℝ³) :
    Tendsto (fun ε => D (step ε) ε c (fun y => u y * D (step ε) ε a v y) x) (𝓝[≠] 0) (𝓝 (del c u x * del a v x + u x * del a (del c v) x)) := by
  have du : Differentiable ℝ u := hu.differentiable le_rfl
  have dv : Differentiable ℝ v := hv.differentiable (by norm_num)
  have inner : ∀ ε y, del c (fun y => u y * D (step ε) ε a v y) y = del c u y * D (step ε) ε a v y + u y * D (step ε) ε a (del c v) y := fun ε y => by
    rw [del_mul (du y) (D_diff dv ε a c y).1, (D_diff dv ε a c y).2]
  choose! t ht using fun ε (ε0 : ε ≠ 0) => D_mean (f := fun y => u y * D (step ε) ε a v y) (fun y => (du y).mul (D_diff dv ε a c y).1) c ε0 x
  have t0 : Tendsto t (𝓝[≠] 0) (𝓝 0) := squeeze_zero_norm' (by filter_upwards [self_mem_nhdsWithin] with ε ε0 using (ht ε ε0).1.le) ((continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds)
  have z : Tendsto (fun ε => x + t ε • dir c) (𝓝[≠] 0) (𝓝 x) := by simpa using (tendsto_const_nhds (x := x)).add (t0.smul_const (dir c))
  have l := ((((del_cont hu c).tendsto x).comp z).mul (D_near (hv.of_le (by norm_num)) a z)).add (((hu.continuous.tendsto x).comp z).mul (D_near (del_smooth (n := 1) hv c) a z))
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε ε0
  rw [(ht ε ε0).2, inner]
  rfl

/-- **The order of two slopes does not count**, for a function with two continuous slopes. -/
theorem del_comm {v : ℝ³ → ℝ} (hv : ContDiff ℝ 2 v) (c a : Fin 3) (x : ℝ³) : del a (del c v) x = del c (del a v) x := by
  have h₁ := D_twice (u := fun _ => 1) contDiff_const hv c a x
  have h₂ := D_twice (u := fun _ => 1) contDiff_const hv a c x
  have e : (fun ε => D (step ε) ε c (fun y => 1 * D (step ε) ε a v y) x) = fun ε => D (step ε) ε a (fun y => 1 * D (step ε) ε c v y) x := funext fun ε => by
    simp only [D_step, one_mul]
    rw [show x + ε • dir c + ε • dir a = x + ε • dir a + ε • dir c by abel, show x + ε • dir c - ε • dir a = x - ε • dir a + ε • dir c by abel,
      show x - ε • dir c + ε • dir a = x + ε • dir a - ε • dir c by abel, show x - ε • dir c - ε • dir a = x - ε • dir a - ε • dir c by abel]
    ring
  rw [e] at h₁
  have := tendsto_nhds_unique h₁ h₂
  simpa [del] using this

/-- A central difference of a central difference, with a factor `u` between them, tends to the slope of `u ∂v`. -/
theorem D_product {u v : ℝ³ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (c a : Fin 3) (x : ℝ³) :
    Tendsto (fun ε => D (step ε) ε c (fun y => u y * D (step ε) ε a v y) x) (𝓝[≠] 0) (𝓝 (del c (fun y => u y * del a v y) x)) := by
  rw [del_mul (hu.differentiable le_rfl x) ((del_smooth (n := 1) hv a).differentiable le_rfl x), ← del_comm hv c a x]
  exact D_twice hu hv c a x

theorem del_add {f g : ℝ³ → ℝ} {x : ℝ³} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (c : Fin 3) : del c (fun y => f y + g y) x = del c f x + del c g x := by
  unfold del
  rw [show (fun y => f y + g y) = f + g from rfl, (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

theorem del_sub {f g : ℝ³ → ℝ} {x : ℝ³} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (c : Fin 3) : del c (fun y => f y - g y) x = del c f x - del c g x := by
  unfold del
  rw [show (fun y => f y - g y) = f - g from rfl, (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  rfl

theorem del_half_sum {F : Fin 3 → ℝ³ → ℝ} {x : ℝ³} (h : ∀ d, DifferentiableAt ℝ (F d) x) (t : ℝ) (c : Fin 3) : del c (fun y => t * ∑ d, F d y) x = t * ∑ d, del c (F d) x := by
  simp only [Fin.sum_univ_three]
  have k := (((h 0).hasFDerivAt.add (h 1).hasFDerivAt).add (h 2).hasFDerivAt).const_mul t
  unfold del
  rw [show (fun y => t * (F 0 y + F 1 y + F 2 y)) = fun y => t * (F 0 + F 1 + F 2) y from rfl, k.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]

/-- **The Christoffel symbols of a metric field on `ℝ³`**, with slopes. -/
noncomputable def gamma (q : ℝ³ × Pair → ℝ) (x : ℝ³) (c a b : Fin 3) : ℝ :=
  1 / 2 * ∑ d, inv q x c d * (del a (fun y => met q y d b) x + del b (fun y => met q y d a) x - del d (fun y => met q y a b) x)

/-- **The Ricci tensor of a metric field on `ℝ³`**: `R_ab = ∂_c Γ^c_ab - ∂_b Γ^c_ac + Γ^c_cd Γ^d_ab - Γ^c_bd Γ^d_ac`. -/
noncomputable def ric (q : ℝ³ × Pair → ℝ) (x : ℝ³) (a b : Fin 3) : ℝ :=
  ∑ c, (del c (fun y => gamma q y c a b) x - del b (fun y => gamma q y c a c) x) + ∑ c, ∑ d, (gamma q x c c d * gamma q x d a b - gamma q x c b d * gamma q x d a c)

/-- **The curvature of a metric field on `ℝ³`**: `R = ∑ g^ab R_ab`. -/
noncomputable def scalar (q : ℝ³ × Pair → ℝ) (x : ℝ³) : ℝ := ∑ a, ∑ b, inv q x a b * ric q x a b

section
variable {q : ℝ³ × Pair → ℝ} (hq : ∀ P, ContDiff ℝ 2 fun y : ℝ³ => q (y, P)) (hpos : ∀ y, Pos (met q y))
include hq

theorem met_field (a b : Fin 3) : ContDiff ℝ 2 fun y : ℝ³ => met q y a b := hq (pair a b)

/-- **The Christoffel symbols on the lattice tend to those of the field** when the spacing goes to zero. -/
theorem chris_limit (x : ℝ³) (c a b : Fin 3) : Tendsto (fun ε => chris (step ε) ε q x c a b) (𝓝[≠] 0) (𝓝 (gamma q x c a b)) :=
  (tendsto_finset_sum _ fun d _ => (((D_limit ((met_field hq d b).of_le (by norm_num)) a x).add (D_limit ((met_field hq d a).of_le (by norm_num)) b x)).sub (D_limit ((met_field hq a b).of_le (by norm_num)) d x)).const_mul _).const_mul _

include hpos

/-- The inverse of a metric field with two continuous slopes has two continuous slopes. -/
theorem inv_field (a b : Fin 3) : ContDiff ℝ 2 fun y : ℝ³ => inv q y a b := by
  have pos : ∀ y, (met q y).det ≠ 0 := fun y => ((pos_iff _).mp (hpos y)).2.2.ne'
  have e : (fun y : ℝ³ => inv q y a b) = fun y => (met q y).det⁻¹ * cof (met q y) a b := funext fun y => by
    rw [inv, inv_cof (pos y)]
    rfl
  have F : ContDiff ℝ 2 fun u : Pair → ℝ => (sym u).det := by
    simp only [det_sym]
    fun_prop
  have G : ContDiff ℝ 2 fun u : Pair → ℝ => cof (sym u) a b := by
    simp only [cof_apply, sym_apply]
    fun_prop
  rw [e]
  exact ((F.comp (contDiff_pi.mpr hq)).inv pos).mul (G.comp (contDiff_pi.mpr hq))

/-- The slope of the Christoffel symbols of the field, term by term. -/
theorem del_gamma (x : ℝ³) (e c a b : Fin 3) : del e (fun y => gamma q y c a b) x = 1 / 2 * ∑ d, (del e (fun y => inv q y c d * del a (fun z => met q z d b) y) x
    + del e (fun y => inv q y c d * del b (fun z => met q z d a) y) x - del e (fun y => inv q y c d * del d (fun z => met q z a b) y) x) := by
  have h : ∀ d a' d' b', DifferentiableAt ℝ (fun y => inv q y c d * del a' (fun z => met q z d' b') y) x := fun d a' d' b' =>
    ((inv_field hq hpos c d).differentiable (by norm_num) x).mul ((del_smooth (n := 1) (met_field hq d' b') a').differentiable le_rfl x)
  have f : (fun y => gamma q y c a b) = fun y => 1 / 2 * ∑ d, (inv q y c d * del a (fun z => met q z d b) y + inv q y c d * del b (fun z => met q z d a) y - inv q y c d * del d (fun z => met q z a b) y) := funext fun y => by
    simp only [gamma, mul_add, mul_sub]
  rw [f]
  refine (del_half_sum (F := fun d y => inv q y c d * del a (fun z => met q z d b) y + inv q y c d * del b (fun z => met q z d a) y - inv q y c d * del d (fun z => met q z a b) y) (fun d => ((h d a d b).add (h d b d a)).sub (h d d a b)) (1 / 2) e).trans ?_
  congr 1
  exact Finset.sum_congr rfl fun d _ => by rw [del_sub (f := fun y => inv q y c d * del a (fun z => met q z d b) y + inv q y c d * del b (fun z => met q z d a) y) ((h d a d b).add (h d b d a)) (h d d a b), del_add (h d a d b) (h d b d a)]

/-- **The central difference of the Christoffel symbols on the lattice tends to the slope of those of the field.** -/
theorem dchris_limit (x : ℝ³) (e c a b : Fin 3) : Tendsto (fun ε => D (step ε) ε e (fun y => chris (step ε) ε q y c a b) x) (𝓝[≠] 0) (𝓝 (del e (fun y => gamma q y c a b) x)) := by
  have L : ∀ ε, D (step ε) ε e (fun y => chris (step ε) ε q y c a b) x = 1 / 2 * ∑ d, (D (step ε) ε e (fun y => inv q y c d * D (step ε) ε a (fun z => met q z d b) y) x
      + D (step ε) ε e (fun y => inv q y c d * D (step ε) ε b (fun z => met q z d a) y) x - D (step ε) ε e (fun y => inv q y c d * D (step ε) ε d (fun z => met q z a b) y) x) := fun ε => by
    simp only [chris, mul_add, mul_sub, D_mul, D_sum, D_add, D_sub]
  have u : ∀ d, ContDiff ℝ 1 fun y : ℝ³ => inv q y c d := fun d => (inv_field hq hpos c d).of_le (by norm_num)
  rw [del_gamma hq hpos]
  refine Tendsto.congr (fun ε => (L ε).symm) ?_
  exact (tendsto_finset_sum _ fun d _ => ((D_product (u d) (met_field hq d b) e a x).add (D_product (u d) (met_field hq d a) e b x)).sub (D_product (u d) (met_field hq a b) e d x)).const_mul _

/-- **The Ricci tensor on the lattice tends to that of the field.** -/
theorem ricci_limit (x : ℝ³) (a b : Fin 3) : Tendsto (fun ε => ricci (step ε) ε q x a b) (𝓝[≠] 0) (𝓝 (ric q x a b)) :=
  (tendsto_finset_sum _ fun c _ => (dchris_limit hq hpos x c c a b).sub (dchris_limit hq hpos x b c a c)).add
    (tendsto_finset_sum _ fun c _ => tendsto_finset_sum _ fun d _ => ((chris_limit hq x c c d).mul (chris_limit hq x d a b)).sub ((chris_limit hq x c b d).mul (chris_limit hq x d a c)))

/-- **The curvature on the lattice tends to the curvature of the continuum.** `q` is a metric field on `ℝ³` with two continuous slopes that is positive everywhere. The places of the lattice are the points of `ℝ³`, and the neighbours of `x` are `x ± ε e_c`. Then the curvature on the lattice at `x` tends to the curvature of the field at `x` when the spacing `ε` goes to zero. -/
theorem curv_limit (x : ℝ³) : Tendsto (fun ε => curv (step ε) ε q x) (𝓝[≠] 0) (𝓝 (scalar q x)) :=
  tendsto_finset_sum _ fun a _ => tendsto_finset_sum _ fun b _ => tendsto_const_nhds.mul (ricci_limit hq hpos x a b)

end

/-- **The momentum constraint of a metric field and a momentum field on `ℝ³`**: `-2 ∂_b (g_ac π^bc) + (∂_a g_bc) π^bc`. -/
noncomputable def flow (q p : ℝ³ × Pair → ℝ) (x : ℝ³) (a : Fin 3) : ℝ :=
  -2 * ∑ b, del b (fun y => ∑ c, met q y a c * momat p y b c) x + ∑ b, ∑ c, del a (fun y => met q y b c) x * momat p x b c

theorem momat_field {p : ℝ³ × Pair → ℝ} (hp : ∀ P, ContDiff ℝ 1 fun y : ℝ³ => p (y, P)) (b c : Fin 3) : ContDiff ℝ 1 fun y : ℝ³ => momat p y b c := by
  simp only [momat, mom_apply]
  split_ifs
  · exact hp _
  · exact (hp _).div_const 2

/-- **The momentum constraint on the lattice tends to that of the continuum**, for a metric field and a momentum field with one continuous slope. -/
theorem push_limit {q p : ℝ³ × Pair → ℝ} (hq : ∀ P, ContDiff ℝ 1 fun y : ℝ³ => q (y, P)) (hp : ∀ P, ContDiff ℝ 1 fun y : ℝ³ => p (y, P)) (x : ℝ³) (a : Fin 3) :
    Tendsto (fun ε => push (step ε) ε q p x a) (𝓝[≠] 0) (𝓝 (flow q p x a)) :=
  ((tendsto_finset_sum _ fun b _ => D_limit (ContDiff.sum fun c _ => (hq (pair a c)).mul (momat_field hp b c)) b x).const_mul (-2)).add
    (tendsto_finset_sum _ fun b _ => tendsto_finset_sum _ fun c _ => (D_limit (hq (pair b c)) a x).mul_const _)

#print axioms D_add
#print axioms D_sub
#print axioms D_sum
#print axioms D_const
#print axioms D_mul
#print axioms torus_comm
#print axioms cof_apply
#print axioms inv_cof
#print axioms D_smooth
#print axioms inv_smooth
#print axioms chris_smooth
#print axioms ricci_smooth
#print axioms curv_smooth
#print axioms momat_add
#print axioms momat_smul
#print axioms push_add
#print axioms push_smul
#print axioms push_sum
#print axioms push_beta
#print axioms beta_smooth
#print axioms beta_fine
#print axioms beta_ham
#print axioms met_blind
#print axioms chris_blind
#print axioms ricci_blind
#print axioms curv_blind
#print axioms push_blind
#print axioms curv_same
#print axioms push_same
#print axioms curv_fine
#print axioms laws_smooth
#print axioms laws_ham_place
#print axioms laws_ham_push
#print axioms laws_energy
#print axioms D_step
#print axioms D_mean
#print axioms del_cont
#print axioms D_near
#print axioms D_limit
#print axioms del_smooth
#print axioms del_mul
#print axioms D_diff
#print axioms D_twice
#print axioms del_comm
#print axioms D_product
#print axioms del_add
#print axioms del_sub
#print axioms del_half_sum
#print axioms met_field
#print axioms chris_limit
#print axioms inv_field
#print axioms del_gamma
#print axioms dchris_limit
#print axioms ricci_limit
#print axioms curv_limit
#print axioms momat_field
#print axioms push_limit
end Latticegravity
