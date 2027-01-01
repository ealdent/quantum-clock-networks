import ModularTime.AreaMark

/-! Conditional loss at a mark and on an event of marks. In a model
with only a population mean constraint, the conditional allowance is
exactly the mean divided by the event mass. -/
noncomputable section
namespace ModularTime.Gowdy.Shared
open Finset Set
set_option maxHeartbeats 900000

variable {X I : Type*} [Fintype I] {c L : X → ℝ} {q E r : ℝ}

theorem mark_bound (hq : 0 < q) (w e : I → ℝ) (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 ≤ e i)
    (hc : ∑ i, w i*e i ≤ E) (i : I) (hi : q ≤ w i) :
    e i ≤ E/q := by
  rw [le_div_iff₀ hq,mul_comm]
  exact (mul_le_mul_of_nonneg_right hi (he i)).trans
    ((single_le_sum (f:=fun k => w k*e k) (fun k _ => mul_nonneg (hw k) (he k))
      (mem_univ i)).trans hc)

/-- The scored record is hidden until the estimate has been returned.
The two alternatives in a worst case need not be in the same population. -/
theorem atom_iff (hq : q ∈ Ioc (0:ℝ) 1) (hn : ∀ x, 0 ≤ c x) (hz : ∃ x, c x = 0) :
    (∀ (w : Bool → ℝ) (x : Bool → X), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∑ i, w i*c (x i)) ≤ E → ∀ i, q ≤ w i → L (x i) ≤ r) ↔
    (∀ x, c x ≤ E/q → L x ≤ r) := by
  constructor
  · intro h y hy
    obtain ⟨z,hz⟩ := hz
    let w : Bool → ℝ := fun i => if i then q else 1-q
    let x : Bool → X := fun i => if i then y else z
    have hw : ∀ i, 0 ≤ w i := by
      rintro (_|_)
      · exact sub_nonneg.mpr hq.2
      exact hq.1.le
    have hs : (∑ i, w i) = 1 := by simp [w]
    have hc : ∑ i, w i*c (x i) ≤ E := by
      simpa [w,x,hz,mul_comm] using (le_div_iff₀ hq.1).mp hy
    exact h w x hw hs hc true le_rfl
  · intro h w x hw _ hc i hi
    exact h _ (mark_bound hq.1 w (fun j => c (x j)) hw (fun _ => hn _) hc i hi)

/-- Subprobability weights for a scored event. This includes randomized
selection based on a withheld record. -/
theorem event_bound (hq : 0 < q) (hE : 0 ≤ E) (w : I → ℝ) (x : I → X)
    (hw : ∀ i, 0 ≤ w i) (hs : q ≤ ∑ i, w i) (hc : ∑ i, w i*c (x i) ≤ E)
    {a : ℝ} (ha : Majorant c L (E/q) r a) :
    ∑ i, w i*L (x i) ≤ (∑ i, w i)*r := by
  have hh (i : I) : w i*L (x i) ≤ w i*r + a*(w i*c (x i)-w i*(E/q)) :=
    (mul_le_mul_of_nonneg_left (ha.2.2 _) (hw i)).trans_eq (by ring)
  have hu : E ≤ (∑ i, w i)*(E/q) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hs (div_nonneg hE hq.le))
    rw [mul_div_cancel₀ _ hq.ne']
  apply le_trans (sum_le_sum (fun i _ => hh i))
  rw [sum_add_distrib,← sum_mul,← mul_sum,sum_sub_distrib,← sum_mul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha.1
    (sub_nonpos.mpr (hc.trans hu)))

/-- Every conditional two-point test embeds in a three-outcome
experiment. The last outcome has zero cost and is excluded at scoring. -/
theorem event_iff (hq : q ∈ Ioc (0:ℝ) 1) (hE : 0 < E)
    (hl : ∀ x, 0 ≤ L x) (hn : ∀ x, 0 ≤ c x) (hz : ∃ x, c x = 0) :
    (∀ (a b d : ℝ) (x y z : X), 0 ≤ a → 0 ≤ b → 0 ≤ d → a+b+d = 1 → q ≤ a+b →
      a*c x + b*c y + d*c z ≤ E → a*L x + b*L y ≤ (a+b)*r) ↔
    Two c L (E/q) r := by
  constructor
  · intro h x y t ht he
    obtain ⟨z,hz⟩ := hz
    have ht' := sub_nonneg.mpr ht.2
    have hc := (le_div_iff₀ hq.1).mp he
    have hu := h (q*(1-t)) (q*t) (1-q) x y z (mul_nonneg hq.1.le ht')
      (mul_nonneg hq.1.le ht.1) (sub_nonneg.mpr hq.2) (by ring) (by linarith)
      (by rw [hz]; linarith only [hc])
    exact le_of_mul_le_mul_left (by linarith only [hu]) hq.1
  · intro h a b d x y z ha hb hd _ hs hc
    obtain ⟨u,hu⟩ := (two_iff (div_pos hE hq.1) hl hz).mp h
    have hf : q*(E/q) = E := mul_div_cancel₀ _ hq.1.ne'
    have he : a*c x + b*c y ≤ (a+b)*(E/q) := by
      linarith only [hc,mul_nonneg hd (hn z),hf,
        mul_le_mul_of_nonneg_right hs (div_pos hE hq.1).le]
    linarith only [mul_le_mul_of_nonneg_left (hu.2.2 x) ha,
      mul_le_mul_of_nonneg_left (hu.2.2 y) hb, mul_le_mul_of_nonneg_left he hu.1]

/-- No positive probability floor gives no finite cost restriction. -/
theorem arbitrarily_rare (hE : 0 < E) (hx : 0 ≤ r) :
    ∃ q ∈ Ioc (0:ℝ) 1, r ≤ E/q := by
  let q := min 1 (E/(r+1))
  have hq : 0 < q := by unfold q; positivity
  refine ⟨q,⟨hq,min_le_left _ _⟩,(le_div_iff₀ hq).mpr ?_⟩
  have hh := (le_div_iff₀ (by linarith : 0 < r+1)).mp (min_le_right 1 (E/(r+1)))
  change q*(r+1) ≤ E at hh
  linarith

end ModularTime.Gowdy.Shared
