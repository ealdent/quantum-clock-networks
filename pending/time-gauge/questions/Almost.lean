import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic

/- The question that is asked about the universe is an input. Does time pass only for special questions? Take a universe with finitely many states, an energy operator `H` and a state `Ψ` of the energy zero.
   A question is a projection. Here it is given by a matrix `c` whose columns are independent "yes" states. -/
namespace Almost
open Matrix Polynomial Filter Topology

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

section ring
variable {A : Type*} [CommRing A]

/-- The projection on the columns of `c`, times the determinant of `d c`. For a question `d` is the adjoint of `c`. -/
def ask (c : Matrix n m A) (d : Matrix m n A) : Matrix n n A := c * (d * c).adjugate * d

/-- The state of the rest at the reading `0`, and the rate at which it changes there, up to factors. -/
def rest (c : Matrix n m A) (d : Matrix m n A) (Ψ : n → A) : n → A := ask c d *ᵥ Ψ
def rate (H : Matrix n n A) (c : Matrix n m A) (d : Matrix m n A) (Ψ : n → A) : n → A := ask c d *ᵥ (H *ᵥ rest c d Ψ)

/-- This is zero for all `i` and `j` if and only if the rate is a multiple of the state, or the state is zero. -/
def turn (H : Matrix n n A) (c : Matrix n m A) (d : Matrix m n A) (Ψ : n → A) (i j : n) : A := rest c d Ψ i * rate H c d Ψ j - rest c d Ψ j * rate H c d Ψ i

variable {B : Type*} [CommRing B] (f : A →+* B)

theorem ask_map (c : Matrix n m A) (d : Matrix m n A) : (ask c d).map f = ask (c.map f) (d.map f) := by
  unfold ask
  rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.map_mul (f := f) (L := d) (M := c)]
  congr 2
  exact RingHom.map_adjugate f _

theorem rest_map (c : Matrix n m A) (d : Matrix m n A) (Ψ : n → A) (i : n) : f (rest c d Ψ i) = rest (c.map f) (d.map f) (f ∘ Ψ) i := by
  unfold rest
  rw [← ask_map, RingHom.map_mulVec]

theorem turn_map (H : Matrix n n A) (c : Matrix n m A) (d : Matrix m n A) (Ψ : n → A) (i j : n) : f (turn H c d Ψ i j) = turn (H.map f) (c.map f) (d.map f) (f ∘ Ψ) i j := by
  have r : ∀ i, f (rate H c d Ψ i) = rate (H.map f) (c.map f) (d.map f) (f ∘ Ψ) i := fun i => by
    unfold rate
    rw [← ask_map, RingHom.map_mulVec]
    congr 2; funext k
    rw [Function.comp_apply, RingHom.map_mulVec]
    congr 2; funext l; exact rest_map f c d Ψ l
  unfold turn
  rw [map_sub, map_mul, map_mul, r, r, rest_map, rest_map]

end ring

/-- The question `c` sees change in the state `Ψ`: its columns are independent, and the rest changes at the reading `0` by more than a factor. -/
def Sees (H : Matrix n n ℂ) (Ψ : n → ℂ) (c : Matrix n m ℂ) : Prop := (cᴴ * c).det ≠ 0 ∧ ∃ i j, turn H c cᴴ Ψ i j ≠ 0

variable {H : Matrix n n ℂ} {Ψ : n → ℂ}

/-- A straight line from one question to another, as polynomials. -/
theorem line {c₁ : Matrix n m ℂ} (h : Sees H Ψ c₁) (c₀ : Matrix n m ℂ) : ∀ᶠ s : ℝ in 𝓝[≠] 0, Sees H Ψ (c₀ + (s : ℂ) • (c₁ - c₀)) := by
  obtain ⟨d₁, i, j, t₁⟩ := h
  let a : Matrix n m ℂ[X] := c₀.map C + (X : ℂ[X]) • (c₁ - c₀).map C
  let b : Matrix m n ℂ[X] := c₀ᴴ.map C + (X : ℂ[X]) • (c₁ - c₀)ᴴ.map C
  let p : ℂ[X] := (b * a).det * turn (H.map C) a b (C ∘ Ψ) i j
  have ea : ∀ s : ℝ, a.map (evalRingHom (s : ℂ)) = c₀ + (s : ℂ) • (c₁ - c₀) := fun s => by ext k l; simp [a]
  have eb : ∀ s : ℝ, b.map (evalRingHom (s : ℂ)) = (c₀ + (s : ℂ) • (c₁ - c₀))ᴴ := fun s => by ext k l; simp [b]
  have eH : ∀ s : ℝ, (H.map C).map (evalRingHom (s : ℂ)) = H := fun s => by ext k l; simp
  have eΨ : ∀ s : ℝ, (evalRingHom (s : ℂ)) ∘ (C ∘ Ψ) = Ψ := fun s => by funext k; simp
  have ep : ∀ s : ℝ, p.eval (s : ℂ) = ((c₀ + (s : ℂ) • (c₁ - c₀))ᴴ * (c₀ + (s : ℂ) • (c₁ - c₀))).det * turn H (c₀ + (s : ℂ) • (c₁ - c₀)) (c₀ + (s : ℂ) • (c₁ - c₀))ᴴ Ψ i j := fun s => by
    have t := turn_map (evalRingHom (s : ℂ)) (H.map C) a b (C ∘ Ψ) i j
    rw [ea, eb, eH, eΨ] at t
    have d : (evalRingHom (s : ℂ)) (b * a).det = ((c₀ + (s : ℂ) • (c₁ - c₀))ᴴ * (c₀ + (s : ℂ) • (c₁ - c₀))).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, ea, eb]
    rw [← t, ← d, ← map_mul]; rfl
  have p0 : p ≠ 0 := fun e => by
    have := ep 1
    rw [e, eval_zero, Complex.ofReal_one, one_smul, add_sub_cancel] at this
    exact mul_ne_zero d₁ t₁ this.symm
  -- A polynomial that is not zero has finitely many roots.
  have fin : {s : ℝ | p.eval (s : ℂ) = 0}.Finite :=
    (p.roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn).subset fun s hs => by simpa [p0] using hs
  have ev : ∀ᶠ s : ℝ in 𝓝[≠] 0, p.eval (s : ℂ) ≠ 0 := by
    have : ({s : ℝ | p.eval (s : ℂ) = 0} \ {0})ᶜ ∈ 𝓝 (0 : ℝ) := (fin.subset Set.diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with s h₁ h₂ e
    exact h₁ ⟨e, h₂⟩
  filter_upwards [ev] with s hs
  rw [ep] at hs
  exact ⟨left_ne_zero_of_mul hs, i, j, right_ne_zero_of_mul hs⟩

/-- **Almost every question sees change, if one does.** The questions that see change are open and dense among all questions with the same number of "yes" states: near every question there are such questions, and
    near such a question there are only such questions. -/
theorem almost {c₁ : Matrix n m ℂ} (h : Sees H Ψ c₁) : IsOpen {c : Matrix n m ℂ | Sees H Ψ c} ∧ Dense {c : Matrix n m ℂ | Sees H Ψ c} := by
  constructor
  · have ca : Continuous fun c : Matrix n m ℂ => ask c cᴴ := by
      unfold ask
      exact (continuous_id.matrix_mul ((continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_adjugate)).matrix_mul continuous_id.matrix_conjTranspose
    have cr : Continuous fun c : Matrix n m ℂ => rest c cᴴ Ψ := ca.matrix_mulVec continuous_const
    have cs : Continuous fun c : Matrix n m ℂ => rate H c cᴴ Ψ := ca.matrix_mulVec (continuous_const.matrix_mulVec cr)
    have cd : Continuous fun c : Matrix n m ℂ => (cᴴ * c).det := (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_det
    have ct : ∀ i j, Continuous fun c : Matrix n m ℂ => turn H c cᴴ Ψ i j := fun i j =>
      (((continuous_apply i).comp cr).mul ((continuous_apply j).comp cs)).sub (((continuous_apply j).comp cr).mul ((continuous_apply i).comp cs))
    have : {c : Matrix n m ℂ | Sees H Ψ c} = {c | (cᴴ * c).det ≠ 0} ∩ ⋃ i, ⋃ j, {c | turn H c cᴴ Ψ i j ≠ 0} := by ext c; simp [Sees]
    rw [this]
    exact (isOpen_ne_fun cd continuous_const).inter (isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_ne_fun (ct i j) continuous_const)
  · intro c₀
    have t : Tendsto (fun s : ℝ => c₀ + (s : ℂ) • (c₁ - c₀)) (𝓝[≠] 0) (𝓝 c₀) := by
      have : Continuous fun s : ℝ => c₀ + (s : ℂ) • (c₁ - c₀) := continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
      have := this.tendsto 0
      simp only [Complex.ofReal_zero, zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto t (line h c₀)

#print axioms turn_map
#print axioms line
#print axioms almost
end Almost
