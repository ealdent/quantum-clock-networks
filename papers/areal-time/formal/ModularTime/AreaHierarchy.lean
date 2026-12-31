import ModularTime.AreaDomains

/-! Universal order test relative to one exact, transported pure reference.
No expansion of a special function and no unstated phase assumption is used
here. The two asymptotic premises are explicit inputs. -/
noncomputable section
namespace ModularTime.Gowdy.Cov
open Real Set Filter
open scoped Topology
set_option maxHeartbeats 1200000

variable {A B H V : Family} {p a b : ℝ} {d : ℕ}

def asymp (H A : Family) (d : ℕ) (a : ℝ) :=
  Tendsto (fun n => (H n).loss (A n)/(tick n)^d) atTop (𝓝 a)

theorem asymp.small (h : asymp H A d a) (hd : 0 < d) :
    Tendsto (fun n => (H n).loss (A n)) atTop (𝓝 0) := by
  unfold asymp at h
  have ht := h.mul (small_tick.pow d)
  rw [zero_pow hd.ne',mul_zero] at ht
  exact ht.congr' (Eventually.of_forall fun i =>
    div_mul_cancel₀ _ (pow_ne_zero _ (tick_pos i).ne'))

/-- A phase-independent lower envelope. -/
def envelope (H A B : Family) (d : ℕ) (n : ℕ) : ℝ :=
  let x := (H n).loss (A n)
  let y := (H n).loss (B n)
  let u := x/(tick n)^d
  let v := y/(tick n)^d
  u+v+u*y/2-√((u*(x+4))*(v*(y+4)))/2

theorem envelope_bound (hh : ∀ i, (H i).ground) (ha : ∀ i, (A i).ground)
    (hb : ∀ i, (B i).ground) (n d : ℕ) :
    envelope H A B d n ≤ (A n).loss (B n)/(tick n)^d := by
  have hp := pow_pos (tick_pos n) d
  have h := angular (hh n) (ha n) (hb n).phys
  let x := (H n).loss (A n)
  let y := (H n).loss (B n)
  let z := (A n).loss (B n)
  let t := tick n ^ d
  have he : ((2*(z-x-y)-x*y)/t)^2 ≤ (x/t*(x+4))*(y/t*(y+4)) := by
    rw [div_pow]
    exact (div_le_div_of_nonneg_right h (sq_nonneg t)).trans_eq
      (by change x*(x+4)*(y*(y+4))/t^2 = _; ring)
  have hu := neg_abs_le ((2*(z-x-y)-x*y)/t)
  have hv := Real.sqrt_le_sqrt he
  rw [Real.sqrt_sq_eq_abs] at hv
  change x/t+y/t+x/t*y/2-√((x/t*(x+4))*(y/t*(y+4)))/2 ≤ z/t
  have e : (2*(z-x-y)-x*y)/t = 2*(z/t-x/t-y/t)-x/t*y := by ring
  have hu' := (neg_le_neg hv).trans hu
  rw [e] at hu'
  linarith only [hu']

theorem envelope_limit (hd : 0 < d) (hA : asymp H A d a) (hB : asymp H B d b) :
    Tendsto (envelope H A B d) atTop (𝓝 (a+b-√((a*4)*(b*4))/2)) := by
  have hx := hA.small hd
  have hy := hB.small hd
  unfold asymp at hA hB
  have h := ((hA.add hB).add ((hA.mul hy).div_const 2)).sub
    (((hA.mul (hx.add_const 4)).mul (hB.mul (hy.add_const 4))).sqrt.div_const 2)
  simpa only [zero_add,mul_zero,zero_div,add_zero,envelope] using h

theorem envelope_pos (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < a+b-√((a*4)*(b*4))/2 := by
  have ht : 0 < (a-b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have h : √((a*4)*(b*4)) < 2*(a+b) := by
    apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    nlinarith
  linarith

/-- If the comparison losses to the exact reference have different leading
coefficients at order h^d, then the two weighted domains coincide precisely
below d-1 and are disjoint at and above d-1. -/
theorem hierarchy (hh : ∀ i, (H i).ground) (ha : ∀ i, (A i).ground)
    (hb : ∀ i, (B i).ground) (hv : ∀ i, (V i).phys) (hd : 0 < d)
    (hA : asymp H A d a) (hB : asymp H B d b)
    (pa : 0 < a) (pb : 0 < b) (hne : a ≠ b) :
    (p+1 < d → (domain p A V ↔ domain p B V)) ∧
    (d ≤ p+1 → ¬(domain p A V ∧ domain p B V)) := by
  have hx := hA.small hd
  have hy := hB.small hd
  have smA := (hx.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ h => h.le)
  have smB := (hy.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ h => h.le)
  have nA (i : ℕ) := nonneg (hh i) (ha i).phys
  have nB (i : ℕ) := nonneg (hh i) (hb i).phys
  constructor
  · intro h
    have da : domain p H A := (budget.leading hd pa nA hA).mpr h
    have db : domain p H B := (budget.leading hd pb nB hB).mpr h
    exact ((domains hh ha hv smA).1 da).symm.trans ((domains hh hb hv smB).1 db)
  · intro h
    have hlim := (hy.const_mul 4).add (hx.const_mul 2)
    norm_num at hlim
    have sm : ∀ᶠ i in atTop, (A i).loss (B i) ≤ 1 := by
      filter_upwards [smA,hlim.eventually (gt_mem_nhds zero_lt_one)] with i hi hu
      have eq : (A i).loss (H i) = (H i).loss (A i) := by unfold loss; rw [symm]
      exact (transfer (ha i) (hh i) (hb i).phys (eq.le.trans hi)).trans
        (by rw [eq]; exact hu.le)
    apply (domains ha hb hv sm).2
    intro bad
    let f (i : ℕ) := max (envelope H A B d i) 0 * (tick i)^d
    have hf (i : ℕ) : 0 ≤ f i :=
      mul_nonneg (le_max_right _ _) (pow_pos (tick_pos i) d).le
    have hc : budget p f := by
      unfold domain budget at bad
      unfold budget
      refine Summable.of_norm_bounded bad (fun i => ?_)
      have h0 := (Real.rpow_pos_of_pos (tick_pos i) (-p)).le
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h0 (hf i))]
      refine mul_le_mul_of_nonneg_left ?_ h0
      apply (le_div_iff₀ (pow_pos (tick_pos i) d)).mp
      exact max_le (envelope_bound hh ha hb i d)
        (div_nonneg (nonneg (ha i) (hb i).phys) (pow_pos (tick_pos i) d).le)
    have hl := (envelope_limit hd hA hB).max (tendsto_const_nhds (x:=(0:ℝ)))
    have hpos := envelope_pos pa pb hne
    rw [max_eq_left hpos.le] at hl
    have hv' : Tendsto (fun i => f i / (tick i)^d) atTop
        (𝓝 (a+b-√((a*4)*(b*4))/2)) := by
      exact hl.congr' (Eventually.of_forall fun i =>
        (mul_div_cancel_right₀ _ (pow_ne_zero d (tick_pos i).ne')).symm)
    exact (not_lt.mpr h) ((budget.leading hd hpos hf hv').mp hc)

end ModularTime.Gowdy.Cov
