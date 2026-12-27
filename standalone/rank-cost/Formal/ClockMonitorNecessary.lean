import Formal.ClockMonitorTransfer

/-!
The off-diagonal matrix element at the write edge
bounds the difference of any two conditional responses.
A reference cannot change this inequality even if its
spectrum is unbounded across a family of experiments.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable (L : Model d X Y) (M : Test d Y) (r : Y → ℂ)
variable (p : Choice d) (l : Flags) (s j : ZMod d)
variable (φ ψ : Source d) (hφ : weight φ = 1) (hψ : weight ψ = 1)
variable (h : weight r = 1) (e : ∀ c, Apparatus.Effect (M c))
variable (b : ℝ) (z : 0 ≤ b)

def safe := Witness.BoundedBy (defect L (watch M X) φ ψ) ((|L.a| * b)^2)
def close (f : Bool → ZMod d → ℝ) (t : ℝ) := ∀ i k, |f true k - f false i| ≤ t
include e hφ hψ in
theorem crossing :
    (dot (put L p stored s (packet (j+s) r))
      (defect L (watch M X) φ ψ (put L p both s (packet j r)))).re =
    L.a * (chance M r false j - chance M r true (j+s)) := by
  rw [defect,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    Selection.dot_sub_r,(watch_effect M e).herm,put_watch,put_watch,
    to_last L r p s j φ ψ hφ hψ,from_first L r p s j φ ψ hφ hψ]
  change (-(L.a:ℂ) * dot (M true (packet (j+s) r)) (packet (j+s) r) -
    -(L.a:ℂ)*dot (packet j r) (M false (packet j r))).re = _
  rw [← (e true).herm,Complex.sub_re,neg_mul,neg_mul,Complex.neg_re,Complex.neg_re,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  unfold chance mean
  ring

include h z hφ hψ e
theorem necessary (a : safe L M φ ψ b) : close (chance M r) b := by
  intro i k
  let x := put L (0,0) both (k-i) (packet i r)
  let y := put L (0,0) stored (k-i) (packet (i+(k-i)) r)
  have g := (re_sq y (defect L (watch M X) φ ψ x)).trans
    (mul_le_mul_of_nonneg_left (a x) (weight_nn _))
  unfold x y at g
  rw [crossing L M r _ _ _ φ ψ hφ hψ e,put_mass,put_mass,packet_mass r h,packet_mass r h,
    one_mul,mul_one,add_sub_cancel,mul_pow,mul_pow,sq_abs] at g
  have t := le_of_mul_le_mul_left g (sq_pos_of_ne_zero L.active)
  rw [abs_sub_comm]
  exact le_of_sq_le_sq (by rw [sq_abs];exact t) z

end ClockNetwork.Monitor
