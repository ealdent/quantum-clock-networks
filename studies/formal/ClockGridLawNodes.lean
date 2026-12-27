import Formal.ClockGridLawMoments

/-!
Subtract the mean using only phase differences. In a short unaliased interval their principal arguments recover the actual energy differences, including for negative energies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.GridLaw
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead (spin)
open OddLag (wave mass center mean)
open scoped Real ComplexConjugate
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p f : X → ℝ} {q g : Y → ℝ} {t : ℝ} {n k : ℕ}
variable {Z : X → ℂ} {W : Y → ℂ} {u v : ℂ}

def node (f : X → ℝ) (t : ℝ) (u : ℂ) (i : X) := u * spin (f i*t)
def Near (f : X → ℝ) (t : ℝ) := ∀ i, |f i * t| < π/2

theorem unit (a : ℝ) : spin a * conj (spin a) = 1 := by
  rw [Complex.mul_conj',ToneRead.unit,Complex.ofReal_one,one_pow]

omit [Fintype X] in
theorem nodes (r : u * conj u = 1) (f : X → ℝ) (t : ℝ) :
    circle (node f t u) := by
  intro i
  rw [node,map_mul,mul_mul_mul_comm,r,unit,one_mul]

omit [Fintype X] in
theorem ratios (r : u * conj u = 1) (f : X → ℝ) (t : ℝ) (i j : X) :
    node f t u i * conj (node f t u j) = spin ((f i-f j)*t) := by
  rw [node,node,map_mul,mul_mul_mul_comm,r,one_mul,ToneRead.conj_spin,← ToneRead.add,
    sub_mul,sub_eq_add_neg]

omit [Fintype X] in
theorem unwrap (h : Near f t) (r : u * conj u = 1) (z : 0 < t) (i j : X) :
    (node f t u i * conj (node f t u j)).arg / t = f i - f j := by
  rw [ratios r,spin,rotation,mul_one,Complex.arg_exp_mul_I]
  have a := abs_lt.mp (h i)
  have b := abs_lt.mp (h j)
  rw [(toIocMod_eq_self _).mpr, mul_div_cancel_right₀ _ z.ne']
  rw [Set.mem_Ioc,sub_mul]
  constructor <;> linarith [a.1,a.2,b.1,b.2]

def decode (p : X → ℝ) (Z : X → ℂ) (t : ℝ) (a : ℂ) :=
  ∑ i, p i * ((a * conj (Z i)).arg / t)

theorem label (s : ∑ i, p i = 1) (h : Near f t) (r : u * conj u = 1)
    (z : 0 < t) (i : X) :
    decode p (node f t u) t (node f t u i) = center p f i := by
  simp only [decode,unwrap h r z,mul_sub,sum_sub_distrib,← sum_mul,s,one_mul,center,OddLag.mean]

end ClockNetwork.GridLaw
