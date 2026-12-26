import Formal.ClockModeRead

/-!
Two copies of the same ring Hamiltonian act independently. Place
one excitation coherently in either ring. This global wave is
stationary even though its two factors need not be energy eigenvectors
conditional on the reading of a wall.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate Real

def half : ℂ := ((√2:ℝ):ℂ)⁻¹
theorem half_norm : half * conj half = 1/2 := by
  rw [half,map_inv₀,Complex.conj_ofReal,← mul_inv,← Complex.ofReal_mul,← sq,
    Real.sq_sqrt (by norm_num)]
  norm_num

abbrev Twin (X : Type) := X → X → ℂ
def share {X : Type} (g h : X → ℂ) : Twin X := fun x y =>
  half * (g x*h y + h x*g y)

def joint (b : Bool) (n q : ℕ) [NeZero n] [Fact (2 < n)] :=
  share (rest n q) (travel b n q)

def together (w : Twin (Basis n q)) : Twin (Basis n q) :=
  fun x y => H (fun z => w z y) x + H (w x) y

theorem linear (g h : Wave n q) (x : Basis n q) (c d : ℂ) :
    H (fun z => c*g z + d*h z) x = c*H g x + d*H h x := by
  simp only [explicit,mul_add,mul_sum]
  have k : ∀ z, (if Wall.Bond (rule n) x z then
      c*g x + d*h x - (c*g z + d*h z) else 0) =
      c*(if Wall.Bond (rule n) x z then g x-g z else 0) +
      d*(if Wall.Bond (rule n) x z then h x-h z else 0) := by intro z; split <;> ring
  simp only [k,sum_add_distrib]
  ring

theorem first_ring (g h : Wave n q) (x y : Basis n q) :
    H (fun z => share g h z y) x = (half*h y)*H g x + (half*g y)*H h x := by
  rw [← linear]
  congr 2
  funext z
  unfold share
  ring

theorem second_ring (g h : Wave n q) (x y : Basis n q) :
    H (share g h x) y = (half*h x)*H g y + (half*g x)*H h y := by
  rw [← linear]
  congr 2
  funext z
  unfold share
  ring

variable (b : Bool) (e : (n:ZMod q) ≠ 0)
include e

theorem twin_stationary : together (joint b n q) = (2+(spacing n:ℂ)) • joint b n q := by
  funext x y
  rw [together,joint,first_ring,second_ring,(stationary e).1,(traveling b e).1]
  simp only [share,Pi.smul_apply,smul_eq_mul]
  ring

end ClockNetwork.Resonance
