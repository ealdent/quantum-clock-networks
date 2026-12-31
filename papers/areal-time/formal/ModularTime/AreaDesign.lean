import ModularTime.GowRay

/-! Optimal allocation of measured harmonics. The same design supplies the
linear estimator and a bound for every adaptive choice in a two-point test. -/
noncomputable section
namespace ModularTime.Gowdy.Design
open Real Finset Filter
open scoped Topology

variable {ι : Type*} [Fintype ι]
variable {m T : ℝ} {d u n z : ι → ℝ}

def feasible (m T : ℝ) : Set (ι → ℝ) :=
  Set.Icc 0 (fun _ => m) ∩ {n | ∑ i, n i ≤ T}

def value (d u n : ι → ℝ) := ∑ i, n i * (u i)^2 / (1 + d i*n i)
def residual (d u n : ι → ℝ) (i : ι) := u i / (1+d i*n i)
def weight (d u n : ι → ℝ) (i : ι) := n i * residual d u n i
def hidden (d u n : ι → ℝ) (i : ι) := d i * weight d u n i

theorem compact : IsCompact (feasible m T : Set (ι → ℝ)) := by
  exact isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)

theorem maximizer (hm : 0 ≤ m) (hT : 0 ≤ T) (hd : ∀ i, 0 ≤ d i) (u : ι → ℝ) :
    ∃ n ∈ feasible m T, IsMaxOn (value d u) (feasible m T) n := by
  have h0 : (0 : ι → ℝ) ∈ feasible m T :=
    ⟨⟨le_rfl,fun _ => hm⟩,by simpa using hT⟩
  apply compact.exists_isMaxOn ⟨0,h0⟩
  apply continuousOn_finset_sum
  intro i _
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro n hn
  have hn0 : 0 ≤ n i := hn.1.1 i
  have := hd i
  change 1+d i*n i ≠ 0
  positivity

theorem segment (hn : n ∈ feasible m T) (hz : z ∈ feasible m T)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (fun i => n i + t*(z i - n i)) ∈ feasible m T := by
  have h (a b c : ℝ) (ha : a ≤ c) (hb : b ≤ c) : a + t*(b-a) ≤ c := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
      mul_nonneg ht.1 (sub_nonneg.mpr hb)]
  refine ⟨⟨fun i => ?_,fun i => h _ _ _ (hn.1.2 i) (hz.1.2 i)⟩,?_⟩
  · change 0 ≤ n i + t*(z i - n i)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ n i from hn.1.1 i),
      mul_nonneg ht.1 (show 0 ≤ z i from hz.1.1 i)]
  · change ∑ i, (n i + t*(z i - n i)) ≤ T
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib]
    exact h _ _ _ hn.2 hz.2

/-- Also used when pointer noise adds a positive mode-dependent term. -/
def signal (h d u n : ι → ℝ) := ∑ i, n i * (u i)^2 / (h i + d i*n i)

/-- A segment suffices, including at boundary optima with zero allocations. -/
theorem directional {h : ι → ℝ} (hh : ∀ i, 0 < h i) (hd : ∀ i, 0 ≤ d i)
    (hn : n ∈ feasible m T) (hz : z ∈ feasible m T)
    (hmax : ∀ t ∈ Set.Icc (0:ℝ) 1,
      signal h d u (fun i => n i + t*(z i - n i)) ≤ signal h d u n) :
    ∑ i, z i * h i * (u i / (h i + d i*n i))^2 ≤
      ∑ i, n i * h i * (u i / (h i + d i*n i))^2 := by
  let f (i : ι) (t : ℝ) := (z i-n i) * h i * (u i)^2 /
    ((h i+d i*n i)*(h i+d i*(n i+t*(z i-n i))))
  have hp (i : ι) : 0 < h i+d i*n i := by
    have : 0 ≤ n i := hn.1.1 i
    have := hd i
    have := hh i
    positivity
  have hlim : Tendsto (fun t => ∑ i, f i t) (𝓝[>] 0) (𝓝 (∑ i, f i 0)) := by
    refine tendsto_finset_sum _ (fun i _ => ?_)
    have hcont : ContinuousAt (f i) 0 := by
      unfold f
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp [(hp i).ne']
    exact hcont.continuousWithinAt
  have hsum : ∑ i, f i 0 ≤ 0 := by
    apply le_of_tendsto hlim
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    let a : ι → ℝ := fun i => n i+t*(z i-n i)
    have ha : a ∈ feasible m T := segment hn hz ⟨ht.1.le,ht.2⟩
    have eq : t * (∑ i, f i t) = signal h d u a - signal h d u n := by
      rw [mul_sum,signal,signal,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      have ha0 : 0 ≤ a i := ha.1.1 i
      have := hd i
      have := hh i
      have ha1 : 0 < h i+d i*a i := by positivity
      have hi := hp i
      change t*((z i-n i)*h i*u i^2 / ((h i+d i*n i)*(h i+d i*a i))) = _
      rw [div_sub_div _ _ ha1.ne' hi.ne', mul_comm (h i+d i*n i), ← mul_div_assoc]
      congr 1
      unfold a
      ring
    exact nonpos_of_mul_nonpos_right (eq.le.trans (sub_nonpos.mpr (hmax t ⟨ht.1.le,ht.2⟩))) ht.1
  apply sub_nonpos.mp
  rw [← sum_sub_distrib]
  refine le_trans (le_of_eq ?_) hsum
  apply sum_congr rfl
  intro i _
  simp only [f,zero_mul,add_zero,div_eq_mul_inv,mul_inv_rev]
  ring

/-- Use exact directional secants so that zero allocations are included. -/
theorem supporting (hd : ∀ i, 0 ≤ d i) (hn : n ∈ feasible m T)
    (hmax : IsMaxOn (value d u) (feasible m T) n) (hz : z ∈ feasible m T) :
    ∑ i, z i * (residual d u n i)^2 ≤ ∑ i, n i * (residual d u n i)^2 := by
  have h := directional (h:=fun _ => 1) (u:=u) (fun _ => one_pos) hd hn hz
    (fun _ ht => hmax (segment hn hz ht))
  simpa only [residual,mul_one] using h

theorem split (hd : ∀ i, 0 ≤ d i) (hn : n ∈ feasible m T) (u : ι → ℝ) (i : ι) :
    hidden d u n i + residual d u n i = u i := by
  have : 0 ≤ n i := hn.1.1 i
  have := hd i
  have hp : 0 < 1+d i*n i := by positivity
  unfold hidden weight residual
  field_simp
  ring

/-- Exact quadratic cost of the design. -/
theorem balance (hd : ∀ i, 0 ≤ d i) (hn : n ∈ feasible m T) (u : ι → ℝ) :
    (∑ i, d i*(weight d u n i)^2) + (∑ i, n i*(residual d u n i)^2) = value d u n := by
  rw [← sum_add_distrib,value]
  apply sum_congr rfl
  intro i _
  have : 0 ≤ n i := hn.1.1 i
  have := hd i
  have hp : 0 < 1+d i*n i := by positivity
  unfold weight residual
  field_simp
  ring

theorem certificate (hd : ∀ i, 0 ≤ d i) (hn : n ∈ feasible m T)
    (hmax : IsMaxOn (value d u) (feasible m T) n) (hz : z ∈ feasible m T) :
    (∑ i, d i*(weight d u n i)^2) + (∑ i, z i*(residual d u n i)^2) ≤ value d u n :=
  (add_le_add_left (supporting hd hn hmax hz) _).trans_eq (balance hd hn u)

def excess (x : ℝ) (c a : ι → ℝ) (i : ι) := max (x * c i - a i) 0

theorem separation (d n c a : ι → ℝ) (x : ℝ) :
    let w := weight d (excess x c a) n
    x * (∑ i, w i*c i) = value d (excess x c a) n + ∑ i, w i*a i := by
  dsimp only
  rw [value,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold weight residual excess
  rcases le_total (x*c i-a i) 0 with hu | hu
  · simp [max_eq_right hu]
  · rw [max_eq_left hu]
    ring

end ModularTime.Gowdy.Design
