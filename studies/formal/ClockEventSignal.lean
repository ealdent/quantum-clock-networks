import Formal.ClockEventCorrelation

/-!
The contrast between the two uniform conditional
ensembles is bounded by the tolerance divided by the
price of the balanced question. This applies to a
single arbitrary test with a quantum reference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y))
variable (r : Y → ℂ) (h : weight r = 1) (ε : ℝ) (b : 0 ≤ ε) (m : usable L T ε)
variable (f : Choice d → ℝ) (a : bit f) (k : regular f (fraction d (d/2)))
def separation (g : Choice d → ℝ) :=
  (∑ q, centered f (fraction d (d/2)) q * g q) / ((d:ℝ)^2*peak d)

include d2 in
theorem charge_pos : 0 < charge L :=
  mul_pos (mul_pos (by norm_num) (abs_pos.mpr L.active)) (Real.sqrt_pos.mpr (peak_pos d2))

include d2 a k in
theorem full_signal : separation f f = 1 := by
  rw [separation,centered_value _ _ k a,peak]
  have j := pos_d (d:=d)
  exact div_self (mul_pos (by positivity) (peak_pos d2)).ne'

def fee (x : ℝ) := 2 * |L.a| * Real.sqrt (spread x)
def bias (x : ℝ) (g : Choice d → ℝ) :=
  (∑ q, centered f x q * g q) / ((d:ℝ)^2 * spread x)

theorem fee_sq (x : ℝ) (w : 0 ≤ spread x) : fee L x ^ 2 = L.a^2*(4*spread x) := by
  rw [fee,mul_pow,mul_pow,sq_abs,Real.sq_sqrt w]
  ring

theorem fee_pos (x : ℝ) (w : 0 < spread x) : 0 < fee L x :=
  mul_pos (mul_pos (by norm_num) (abs_pos.mpr L.active)) (Real.sqrt_pos.mpr w)

include d2 h b m a in
theorem response_bound (x : ℝ) (w : 0 < spread x) (j : regular f x) :
    fee L x * |bias f x (outcome L T r)| ≤ ε := by
  have p := pos_d (d:=d)
  have z := bilinear d2 L T r h ε m (centered f x) (fun _ => 1)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,all_real,mul_one,
    centered_sq f _ j a,cancel L _ _ (zero_sums _ _ j)] at z
  apply le_of_sq_le_sq _ b
  rw [mul_pow,fee_sq L x w.le,sq_abs,bias,div_pow]
  change (-(2*L.a)*_)^2 ≤ (d:ℝ)^2*spread x*(ε^2*(d:ℝ)^2) at z
  field_simp
  nlinarith only [z]

include d2 h b m a k in
theorem signal : charge L * |separation f (outcome L T r)| ≤ ε :=
  response_bound d2 L T r h ε b m f a _ (peak_pos d2) k

end ClockNetwork.Event
