import Formal.ClockTwinWidth

/-!
In a product row the energy carried by the first factor cancels
from a two by two determinant. Only the second clock's level spacing
survives. No spectral assumption is made on the first clock.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Readout

def independent {X : Type} (f u : X → ℂ) : Twin X := fun x y => f x * u y
def mismatch (E : ℝ) (w : Twin (Basis n q)) : Twin (Basis n q) :=
  fun x y => together w x y - E * w x y

theorem hermitian_raw {B : Type} [Fintype B] (g : Policy (graph n) B)
    (u v : Wall.Space n q B → ℂ) : ∀ I : Fintype (Wall.Space n q B),
    @dot _ I u (Wall.H g v) = @dot _ I (Wall.H g u) v := by
  let std : Fintype (Wall.Space n q B) := inferInstance
  intro I
  have k := Subsingleton.elim I std
  subst I
  exact Laplacian.hermitian (Wall.Bond g) (Wall.price g) (fun _ _ m => m.symm) u v

theorem hermitian (u v : Wave n q) : dot u (H v) = dot (H u) v :=
  hermitian_raw _ _ _ (inferInstance : Fintype (Basis n q))

theorem eigen_dot (v u : Wave n q) (r : ℝ) (h : H v = (r:ℂ) • v) :
    dot v (H u) = (r:ℂ) * dot v u := by
  rw [hermitian,h,← dual,← dual u v]
  change conj (dot u (fun x => ↑r*v x)) = _
  rw [scaled_dot,map_mul,Complex.conj_ofReal]

theorem scaled_H (u : Wave n q) (c : ℂ) (x : Basis n q) :
    H (fun y => c*u y) x = c * H u x := by
  simpa only [zero_mul,add_zero] using linear u u x c 0

variable (E : ℝ) (f u : Wave n q) (x : Basis n q)

theorem mismatch_row :
    mismatch E (independent f u) x =
      fun y => (H f x - E * f x)*u y + f x * H u y := by
  funext y
  unfold mismatch together independent
  rw [scaled_H,
    show (fun z => f z*u y) = fun z => u y*f z from funext fun _ => mul_comm ..,scaled_H]
  ring

theorem project (v : Wave n q) (r : ℝ) (h : H v = (r:ℂ) • v) :
    dot v (mismatch E (independent f u) x) =
      (H f x - E * f x + f x * r) * dot v u := by
  rw [mismatch_row,linear_dot,eigen_dot v u r h]
  ring

variable (b : Bool) (e : (n:ZMod q) ≠ 0)
def modes (b : Bool) (e : (n:ZMod q) ≠ 0) : Modes (Basis n q) :=
  ⟨rest n q,travel b n q,(stationary e).2,(traveling b e).2,orthogonal b e⟩

theorem spacing_identity :
    let M := modes b e
    let v := mismatch E (independent f u) x
    dot M.g u * dot M.h v - dot M.h u * dot M.g v =
      spacing n * f x * dot M.g u * dot M.h u := by
  have a := project E f u x (rest n q) 1 (by
    rw [Complex.ofReal_one,one_smul]; exact (stationary e).1)
  have d := project E f u x (travel b n q) (1+spacing n) (by
    rw [Complex.ofReal_add,Complex.ofReal_one]; exact (traveling b e).1)
  dsimp only [modes]
  rw [d,a,Complex.ofReal_add,Complex.ofReal_one]
  ring

end ClockNetwork.Resonance
