import DustTowers
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Polynomial coordinates of all Hamiltonian towers
-/

noncomputable section
namespace DustEnergy.Towers
open Module
open scoped Polynomial

variable {W : Type} [AddCommGroup W] [Module ℂ W] {H : Module.End ℂ W}
variable (T : Towers H)

open Classical in
def row (i : T.Index) : W →ₗ[ℂ] ℂ[X] :=
  T.basis.constr ℂ (fun p => if i = p.1 then Polynomial.X ^ p.2 else 0)

theorem row_basis (i j : T.Index) (n : ℕ) [Decidable (i = j)] :
    T.row i (T.basis (j,n)) = if i = j then Polynomial.X ^ n else 0 := by
  rw [row, Basis.constr_basis]
  by_cases h : i = j <;> simp [h]

theorem row_coeff (i : T.Index) (n : ℕ) (x : W) :
    (T.row i x).coeff n = T.basis.repr x (i,n) := by
  classical
  have h : (Polynomial.lcoeff ℂ n).comp (T.row i) = T.basis.coord (i,n) := by
    apply T.basis.ext
    rintro ⟨j,m⟩
    rw [LinearMap.comp_apply, row_basis, Polynomial.lcoeff_apply, Basis.coord_apply, Basis.repr_self]
    by_cases eq : i = j
    · simp [eq, Finsupp.single_apply, Polynomial.coeff_X_pow, eq_comm]
    · simp [eq]
  exact LinearMap.congr_fun h x

theorem row_ext {x y : W} (h : ∀ i, T.row i x = T.row i y) : x = y := by
  apply T.basis.repr.injective
  ext ⟨i,n⟩
  rw [← T.row_coeff, ← T.row_coeff, h i]

theorem row_raise (i : T.Index) (x : W) :
    T.row i (H x) = Polynomial.X * T.row i x := by
  classical
  have h : (T.row i).comp H = (LinearMap.mulLeft ℂ Polynomial.X).comp (T.row i) := by
    apply T.basis.ext
    rintro ⟨j,n⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, T.step, T.row_basis, T.row_basis]
    by_cases e : i = j <;> simp [e, pow_succ']
  exact LinearMap.congr_fun h x

#print axioms row_basis
#print axioms row_coeff
#print axioms row_ext
#print axioms row_raise
end DustEnergy.Towers
