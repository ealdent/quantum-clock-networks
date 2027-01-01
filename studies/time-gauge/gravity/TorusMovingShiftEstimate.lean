import TorusMovingShiftStretch
import TorusMovingShiftTransport
import TorusMovingShiftSource

/-! # Quadratic estimate for the complete corrector contribution -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open TorusSpace Wheeler
open TorusStaticKin (lap hess correction)
open TorusLapse (Cap)
open Finset
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {z z' : Q} {J J' : Tensor R} {a a' b : R} {ε δ m : ℝ}
variable {X B B' U A : Tensor R} {Y Y' : Vec R} {f y : R} {K : ℝ}
open Corrector (Bound)

namespace Shift

private theorem product {p q x : ℝ} (he : 0 ≤ ε) (hm : 0 ≤ m)
    (hk : m ≤ K^3) (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p ≤ x) (hq' : q ≤ x) :
    m*ε*p*q ≤ K^3*ε*x^2 := by
  have hk' := hm.trans hk
  have hx := hp.trans hp'
  rw [mul_assoc (m*ε),sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hk he) (mul_le_mul hp' hq' hq hx)
    (mul_nonneg hp hq) (mul_nonneg hk' he)

private theorem combine {a b t r w v x : ℝ} (hk : 1 ≤ K) (he : 0 ≤ ε)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hx : 0 ≤ x)
    (ht : |t - 1/2*r| ≤ 972*K^2*ε*w*x)
    (hr : |r| ≤ ε*w*(K*(w+v+x)) + ε*w*(9*K*v) + 1296*K^3*ε*w^2)
    (ha : |a| ≤ 324*K^2*ε*w*x) (hb : |b| ≤ 324*K^2*ε*w*x) :
    |t+a+b| ≤ 4096*K^3*ε*(w+v+x)^2 := by
  have hK : 0 ≤ K := le_trans zero_le_one hk
  have hK₂ : K^2 ≤ K^3 := pow_le_pow_right₀ hk (by decide)
  have hK₁ : K ≤ K^3 := by simpa using (pow_le_pow_right₀ hk (by decide : 1 ≤ 3))
  have sw : w ≤ w+v+x := by linarith
  have sv : v ≤ w+v+x := by linarith
  have sx : x ≤ w+v+x := by linarith
  have hs := hw.trans sw
  have ww := product he (pow_nonneg hK 3) le_rfl hw hw sw sw
  have wv := product he hK hK₁ hw hv sw sv
  have wx := product he (sq_nonneg K) hK₂ hw hx sw sx
  have ws := product he hK hK₁ hw hs sw le_rfl
  have pos : 0 ≤ K^3*ε*(w+v+x)^2 := by positivity
  obtain ⟨t₁,t₂⟩ := abs_le.mp ht
  obtain ⟨r₁,r₂⟩ := abs_le.mp hr
  obtain ⟨a₁,a₂⟩ := abs_le.mp ha
  obtain ⟨b₁,b₂⟩ := abs_le.mp hb
  apply abs_le.mpr
  constructor
  · linarith only [ww,wv,wx,ws,pos,t₁,r₁,a₁,b₁]
  linarith only [ww,wv,wx,ws,pos,t₂,r₂,a₂,b₂]

theorem corrector (hk : 1 ≤ K) (hj : ∀ i j, Bound True ((g z).b i j) K)
    (ha : ∀ i j, Bound True (A i j) K) (hy : ∀ r, Bound True (Y r) ε)
    (hB : U + gaugePart z f = B)
    (hr : L (LinearRic (g z).b X - pair A B) ≤ K*(W (grad chart f) + M U + H1 X)) :
    |avg (pair (gaugePart z f) (lie chart Y X))| ≤
      12288*K^3*ε*(W (grad chart f) + M U + H1 X)^2 := by
  have hd : Sym (gaugePart z f) :=
    LatticeLift.sym_scale (TorusStaticKin.correction_sym (g z).sb f) _
  rw [decompose hd,show 12288*K^3*ε*(W (grad chart f)+M U+H1 X)^2 =
    3*(4096*K^3*ε*(W (grad chart f)+M U+H1 X)^2) by ring]
  refine sum_bound fun r => ?_
  refine combine hk (hy r).nonneg (W_nonneg _) (M_nonneg _) (size X)
    (transport_bound hj (hy r) X f r) (source hj ha (hy r) hB hr r) ?_ ?_
  · exact stretch_bound hj (entry X r) (d_entry X r) ((hy r).2 trivial) f
  exact stretch_bound (V:=transpose X r) hj (fun i => entry X i r)
    (fun i j => d_entry X i r j) ((hy r).2 trivial) f

theorem controlled (hk : 1 ≤ K) (hy : ∀ r, Bound True (Y r) ε)
    (f : R) (X U : Tensor R) :
    |avg (pair U (lie chart Y X))| ≤
      81*K^3*ε*(W (grad chart f)+M U+H1 X)^2 := by
  have hk' : 1 ≤ K^3 := one_le_pow₀ hk
  have hw := W_nonneg (grad chart f)
  have hv := M_nonneg U
  have hx := size X
  have h := product (hy 0).nonneg zero_le_one hk' hv hx
    (show M U ≤ W (grad chart f)+M U+H1 X by linarith)
    (show H1 X ≤ W (grad chart f)+M U+H1 X by linarith)
  refine (strong (fun x k => (hy k).1 x) (fun x r k => (hy k).2 trivial x r) X U).trans ?_
  linarith only [h]

#print axioms corrector
#print axioms controlled

end Shift

end ADM.Quantum.Motion.Moving
