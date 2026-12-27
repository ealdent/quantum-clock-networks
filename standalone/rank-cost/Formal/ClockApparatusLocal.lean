import Formal.ClockApparatusHamiltonian

/-!
Two hidden flag configurations probe the same local
detector. The four dial edges therefore imply a minimum
error even with a finite, coherent timing reference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Offset
variable (r : Reference Y) (p : Offset.Top) (a : ℝ)
def width := (a*p.level/2)^2 + r.variance

theorem width_pos (g : a ≠ 0) : 0 < width r p a := by
  have b : 0 < p.level := by linarith [p.low]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero
    (div_ne_zero (mul_ne_zero g b.ne') (by norm_num))) r.nonnegative

variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)
variable {m : ℕ} [NeZero m]
def permitted (Q : Meter m (Flag.Window d)) :=
  ∀ i, r.realizes (system φ ψ P a) (Flag.lift (Flag.effect Q i) (Bank d X))

include s h k
theorem local_limit (M : Operator (Flag.Window d))
    (v w : Flag.Window d → ℂ) (b : weight v = 1) (c : weight w = 1)
    (t : r.realizes (system φ ψ P a) (Flag.lift M (Bank d X))) :
    2*a^2*(link v w).re^2 ≤ width r p a * (1 - mean M v + mean M w) := by
  have l := r.penalty _ _ (system_herm φ ψ P a s) _
    (input P false v) (input P true w) ((probe_mass ..).trans b)
    ((probe_mass ..).trans c) (different ..)
    (controlled φ ψ v P a p h k false b) (controlled φ ψ w P a p h k true c) t
  rw [across] at l
  simp only [input,probe_mean,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num] at l
  unfold width
  linarith only [l]

theorem budget (Q : Meter m (Flag.Window d)) (t : permitted r a φ ψ P Q)
    (i : ZMod m) (v w : Flag.Window d → ℂ) (b : dot v v = 1) (c : dot w w = 1) :
    2*a^2*(link v w).re^2 ≤ width r p a * (1 - Flag.expect Q i v + Flag.expect Q i w) := by
  rw [dot_self] at b c
  have g := local_limit r p a φ ψ P s h k _ v w
    (Complex.ofReal_injective (b.trans Complex.ofReal_one.symm))
    (Complex.ofReal_injective (c.trans Complex.ofReal_one.symm)) (t i)
  simpa only [mean,Flag.form,Flag.expect] using g

end ClockNetwork.Apparatus
