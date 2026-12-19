import Formal.ClockOffsetStability

/-!
Start with an incorrect pointer value j and follow
the same gates using the positive mode amplitudes.
An inactive bank still has its correct source state.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

namespace Profile
variable (q : Profile)
def coeff : Flags → ℝ
  | (false,false,false) => q.r
  | (true,false,false) => q.a
  | (false,true,false) => q.a
  | (true,true,false) => q.c
  | (true,true,true) => q.e
  | _ => 0

def size := q.r^2+2*q.a^2+q.c^2+q.e^2
theorem size_pos : 0 < q.size := by
  have := q.root_pos
  unfold size
  positivity

theorem identity :
    q.r^2 + 2*(q.a-q.r)^2 + 2*(q.c-q.a)^2 + (q.e-q.c)^2 = q.level*q.size := by
  unfold size
  linear_combination q.r*q.root + 2*q.a*q.side + q.c*q.join + q.e*q.endpt

end Profile

variable (A B : Family (ZMod d) X) (q : Profile) (j : ZMod d) (p : Choice d)
def wrong (l : Flags) := if valid l then signal A B (lag p l) (j+record p l) else 0
def mode (l : Flags) := (q.coeff l:ℂ) • wrong A B j p l
def trial (z : Policy d) (t : Space d X) := z t.1 * mode A B q j t.1 t.2.1 t.2.2

theorem trial_row (z : Policy d) : row (trial A B q j z) p = z p • mode A B q j p := rfl

theorem trial_independent (i : Bool) (l : Flags) (y x : ZMod d) (h : ready i l) :
    mode A B q j (arrange i x y) l = mode A B q j (arrange i 0 y) l := by
  rcases l with ⟨_|_,_|_,_|_⟩ <;> cases i <;>
    simp [mode,wrong,ready,arrange,valid,lag,record] at *

theorem trial_port (z : Policy d) (i : Bool) (l : Flags) (y : ZMod d) (k : Device d X)
    (h : ready i l) : port (trial A B q j z) i l y k =
      mode A B q j (arrange i 0 y) l k • line z i y := by
  funext x
  simp only [port,trial]
  rw [trial_independent A B q j i l y x h,Pi.smul_apply,smul_eq_mul,line,mul_comm]

theorem trial_sources (φ ψ : Source d) (h : weight φ = 1) (k : weight ψ = 1) :
    energy A B φ ψ (trial A B q j (inputs φ ψ)) =
      cost A B (trial A B q j (inputs φ ψ)) := by
  obtain ⟨l,r⟩ := (pin_product φ ψ (inputs φ ψ) h).mpr ⟨1,(one_smul _ _).symm⟩
  have g (i : Bool) (ω : Source d) (hw : weight ω = 1)
      (e : ∀ y, ∃ b : ℂ, line (inputs φ ψ) i y = b • ω) :
      localCost i (pin ω) (trial A B q j (inputs φ ψ)) = 0 := by
    apply (local_zero ..).mpr
    intro w t y z
    rw [trial_port A B q j _ i w y z t,map_smul,(pin_kernel _ _ hw).mpr (e y),smul_zero]
  rw [energy,g true φ h l,g false ψ k r,add_zero,add_zero]

end ClockNetwork.Offset
