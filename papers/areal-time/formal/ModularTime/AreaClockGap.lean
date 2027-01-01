import ModularTime.AreaClockGreen

/-! Sharp universal lower bound from the spectral gap. Equality
is attained when the link form is precisely the weighted variance. -/
noncomputable section
namespace ModularTime.Gowdy.ClockGraph
open Finset Real
set_option maxHeartbeats 1400000

variable {V H : Type*} [Fintype V] (G : Network V H)
variable {b : ℝ}

def mean (f : V → ℝ) := ∑ i, G.prob i*f i
def variance (f : V → ℝ) := mass G f - mean G f ^ 2
def boundGap (q b : ℝ) := q*(1+b)/(1+q*b)

theorem var_identity (f : V → ℝ) :
    variance G f = ∑ i, G.prob i*(f i-mean G f)^2 := by
  have h (i : V) : G.prob i*(f i-mean G f)^2 =
      G.prob i*(f i)^2-2*mean G f*(G.prob i*f i)+G.prob i*(mean G f)^2 := by ring
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,G.normalized,variance,mass]
  unfold mean
  ring

theorem complete (f : V → ℝ) :
    (∑ i, ∑ j, G.prob i * G.prob j * (f i-f j)^2)/2 = variance G f := by
  have h (i : V) :
      ∑ j, G.prob i * G.prob j * (f i-f j)^2 =
      G.prob i*(f i)^2-2*mean G f*(G.prob i*f i)+G.prob i*mass G f := by
    have he (j : V) : G.prob i * G.prob j * (f i-f j)^2 =
        G.prob j*(G.prob i*(f i)^2)-2*(G.prob j*f j)*(G.prob i*f i)
        + G.prob i*(G.prob j*(f j)^2) := by ring
    simp_rw [he]
    rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← mul_sum,← mul_sum,
      G.normalized,one_mul]
    rfl
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,G.normalized,variance,mass]
  unfold mean
  ring

theorem var_floor (r : V) (hb : 0 ≤ b) (f : V → ℝ) (hf : f r = 1) :
    boundGap (G.prob r) b ≤ mass G f + b*variance G f := by
  let q := G.prob r
  let m := mean G f
  have hq : 0 < q := G.positive r
  have he : 0 < 1+q*b := by positivity
  have h (i : V) : (1+b) * (G.prob i*(f i)^2 + b*(G.prob i*(f i-m)^2)) =
      G.prob i*((1+b)*f i-b*m)^2 + G.prob i*(b*m^2) := by ring
  have hh := sum_congr (s₁:=univ) rfl (fun i _ => h i)
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib,← sum_mul,
    G.normalized,one_mul] at hh
  have hs : q*((1+b)*f r-b*m)^2 ≤ ∑ i, G.prob i*((1+b)*f i-b*m)^2 :=
    single_le_sum (f:=fun i => G.prob i*((1+b)*f i-b*m)^2)
      (fun i _ => mul_nonneg (G.positive i).le (sq_nonneg _)) (mem_univ r)
  rw [hf] at hs
  rw [var_identity]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+b)
  rw [mass,hh]
  apply le_trans _ (add_le_add_right hs (b*m^2))
  change (1+b)*(q*(1+b)/(1+q*b)) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ he]
  linarith only [mul_nonneg hb (sq_nonneg ((1+q*b)*m-q*(1+b)))]

theorem gap [Fintype H] (r : V) (hb : 0 ≤ b)
    (hg : ∀ f, variance G f ≤ motion G f) :
    boundGap (G.prob r) b ≤ price G r 1 b := by
  let f := peak G r 1 b
  have hh : f r = 1 := (peak_mem G r 1 b).2
  change _ ≤ 1*mass G f + b*motion G f
  rw [one_mul]
  exact (var_floor G r hb f hh).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hg f) hb))

theorem exact_gap [Fintype H] (r : V) (hb : 0 ≤ b)
    (hg : ∀ f, variance G f = motion G f) :
    price G r 1 b = boundGap (G.prob r) b := by
  classical
  apply le_antisymm _ (gap G r hb (fun f => (hg f).le))
  let q := G.prob r
  let z := q*b/(1+q*b)
  let f := fun i => if i = r then (1:ℝ) else z
  have hh (a : ℝ) :
      (∑ i, G.prob i*(if i = r then (1:ℝ) else a)) = q*(1-a)+a := by
    have h (i : V) : G.prob i*(if i = r then (1:ℝ) else a) =
        (if i = r then G.prob i*(1-a) else 0) + G.prob i*a := by split <;> ring
    simp_rw [h]
    rw [sum_add_distrib,Fintype.sum_ite_eq',← sum_mul,G.normalized,one_mul]
  have hm : mass G f = q*(1-z^2)+z^2 := by
    simpa only [mass,f,ite_pow,one_pow] using hh (z^2)
  have hu : mean G f = q*(1-z)+z := hh z
  apply (clamp G r zero_le_one hb f (by simp [f])).trans
  rw [form,← hg,variance,hm,hu,boundGap]
  have hq : 0 < q := G.positive r
  change _ ≤ q*(1+b)/(1+q*b)
  unfold z
  exact le_of_eq (by field_simp; ring)

end ModularTime.Gowdy.ClockGraph
