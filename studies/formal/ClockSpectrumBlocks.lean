import Formal.ClockSpectrumSources

/-!
Each choice of three projection eigenvalues gives an eight-word
invariant subspace. Pairing with any physical eigenstate recovers
the scalar equations there, without measuring a source.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Universal Selection

def penalty (a b r : ℝ) (l : Flags) := toll r l + charge true l a + charge false l b

def reduce {V : Type} [Add V] [Zero V] [Sub V] [SMul ℂ V]
    (a b r : ℝ) (f : Flags → V) (l : Flags) :=
  graphForm f l + (penalty a b r l:ℂ) • f l

def Solves (a b r e : ℝ) (f : Flags → ℂ) :=
  ∀ l, reduce a b r f l = (e:ℂ) * f l

variable (A B : Family (ZMod d) X) (φ ψ : Source d)
variable {α β : Source d} {w : Device d X → ℂ} {a b r : ℝ}
variable (h : weight φ=1) (k : weight ψ=1)
variable (f : Rate φ α a) (g : Rate ψ β b) (j : Rate (initialState A B) w r)
include h k f g j

theorem invariant (l : Flags) :
    Offset.law A B φ ψ (sheet A B α β w l) = reduce a b r (sheet A B α β w) l := by
  rw [Offset.law,LinearMap.add_apply,LinearMap.add_apply,graph A B α β w r j,
    private_action A B α β w true l φ h a f,private_action A B α β w false l ψ k b g,
    reduce,penalty]
  simp only [Complex.ofReal_add,add_smul,add_assoc]

theorem equations (v : Space d X → ℂ) (e : ℝ) (t : Eigen (Offset.law A B φ ψ) e v) :
    Solves a b r e (fun l => dot (sheet A B α β w l) v) := by
  intro l
  have m := Offset.symmetric A B φ ψ (sheet A B α β w l) v
  rw [t,dot_scale_r,invariant A B φ ψ h k f g j l] at m
  have z (p : Prop) [Decidable p] (u : Space d X → ℂ) :
      dot (if p then u else 0) v = if p then dot u v else 0 := by
    split <;> simp [dot]
  rw [m]
  simp only [reduce,graphForm,Universal.difference,dot_plus,z,dot_sub_l,dot_scale_l,
    Complex.conj_ofReal,smul_eq_mul]

end ClockNetwork.Spectrum
