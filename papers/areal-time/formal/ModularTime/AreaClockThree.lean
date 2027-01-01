import ModularTime.AreaClockMixture
import ModularTime.AreaClockGreen

/-! A small capacity at just one label suffices to spoil the leading
constant. Two nearby labels share the ordinary data. A rare component
at the first reproduces the reference of a third, remote label. -/
noncomputable section
namespace ModularTime.Gowdy.ClockGraph.Three
open Finset Real ClockTrace Sharp
set_option maxHeartbeats 1400000

variable {I : Type*} [Fintype I] {p q : I → ℝ} {A B g r s t ε u v w : ℝ}

theorem cross (hε : 0 < ε) (x y z : ℝ) :
    (1-ε)*(z-y)^2 ≤ (x-y)^2 + (1/ε)*(x-z)^2 := by
  rw [one_div,inv_mul_eq_div,← sub_le_iff_le_add',le_div_iff₀ hε]
  linarith only [sq_nonneg ((x-z)+ε*(z-y)),mul_nonneg hε.le (sq_nonneg (x-z))]

theorem cost_pair (g : I → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (u v : ℝ) :
    (v-u)^2/2 ≤ mse p g u + mse p g v := by
  have h := split_risk p g ((v+u)/2) ((v-u)/2) ht
  rw [show (v+u)/2+(v-u)/2=v by ring,show (v+u)/2-(v-u)/2=u by ring] at h
  have ht' : 0 ≤ mse p g ((v+u)/2) :=
    sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
  linarith only [h,ht']

theorem risk (f : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (ht : ∑ i, p i = 1) (hs : ∑ i, q i = 1) (hr : 0 ≤ r) (hl : r ≤ 1)
    (hε : 0 < ε) (u v w : ℝ) :
    let R := max (max (mse (blend r p q) f u) (mse p f v)) (mse q f w)
    (1-r)*(v-u)^2/4+r*(1-ε)*(w-u)^2/2 ≤ (1+r/(2*ε))*R := by
  intro R
  have ha : (1-ε)*(w-u)^2 ≤ mse q f u + (1/ε)*mse q f w := by
    have h := sum_le_sum (s:=univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (cross hε (f i) u w) (hq i))
    simp only [mul_add,← sum_mul,hs,one_mul,mul_left_comm (q _) (1/ε),sum_add_distrib,← mul_sum] at h
    exact h
  have hb : mse (blend r p q) f u = (1-r)*mse p f u + r*mse q f u := by
    simp only [mse,blend,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  have hu : mse (blend r p q) f u ≤ R := le_max_of_le_left (le_max_left _ _)
  have hv : mse p f v ≤ R := le_max_of_le_left (le_max_right _ _)
  have hw : mse q f w ≤ R := le_max_right _ _
  have h0 : 0 ≤ mse p f v := sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
  rw [show r/(2*ε) = r*(1/ε)/2 by ring]
  linarith only [hb,hu,hv,mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ r*(1/ε)),
    mul_le_mul_of_nonneg_left (cost_pair f hp ht u v) (sub_nonneg.mpr hl),
    mul_le_mul_of_nonneg_left ha hr,mul_nonneg hr h0]

def first (A B g : ℝ) := A-(1-B/2)*g/(2*A)
def second (A B g : ℝ) := A-B*g/(16*A)

theorem slack (ha : 0 < A) (hb : 0 < B) (hl : B ≤ 1) (hg : 0 < g) (hu : g ≤ B*A^2) :
    0 < first A B g ∧ 0 < second A B g ∧
    (first A B g)^2 + (1-B)*g < A^2 ∧ (second A B g)^2 < A^2 ∧
    A^2 + B*g/8 ≤ ((first A B g+second A B g)/2)^2 + (1-B/8)*g/2 := by
  have h0 : g ≤ A^2 := hu.trans (mul_le_of_le_one_left (sq_nonneg _) hl)
  let x := (1-B/2)*g/(2*A)
  let y := B*g/(16*A)
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) hg.le) (by positivity)
  have hy : 0 < y := by unfold y; positivity
  have hu1 : x ≤ g/(2*A) := div_le_div_of_nonneg_right
    (mul_le_of_le_one_left hg.le (by linarith)) (by positivity)
  have hu2 : g/(2*A) ≤ A/2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hu3 : y ≤ A/16 := by
    unfold y
    rw [div_le_iff₀ (by positivity)]
    linarith only [(mul_le_of_le_one_left hg.le hl).trans h0]
  have h1 : 2*A*x = (1-B/2)*g := by unfold x; field_simp
  have h2 : 16*A*y = B*g := by unfold y; field_simp
  have h3 : x^2 ≤ B*g/4 := by
    apply (pow_le_pow_left₀ hx hu1 2).trans
    rw [div_pow,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hu hg.le]
  change 0 < A-x ∧ 0 < A-y ∧ (A-x)^2+(1-B)*g < A^2 ∧ (A-y)^2 < A^2 ∧
    A^2+B*g/8 ≤ ((A-x+(A-y))/2)^2+(1-B/8)*g/2
  exact ⟨by linarith,by linarith,by linarith only [h1,h3,mul_pos hb hg],
    by linarith only [mul_pos hy (show 0 < 2*A-y by linarith)],
    by linarith only [h1,h2,sq_nonneg (x+y)]⟩

end ModularTime.Gowdy.ClockGraph.Three
