import ModularTime.AreaAverage
import ModularTime.AreaDynamics

/-! Consistency of a raw, target-independent position ratio at the cubic
boundary. State-dependent bias is paid with the occupation budget. -/
noncomputable section
namespace ModularTime.Gowdy.Pair
open Real Filter Set Finset
open scoped Topology
set_option maxHeartbeats 850000

def cubic (p q : ℕ → ℝ) := Summable (fun i => (p i-q i)^2/(odd i)^3)
def infer (c : ℝ) (p : ℕ → ℝ) (n : ℕ) := estimate (range n) odd p c
def floorAt (c : ℝ) (p : ℕ → ℝ) (x D : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |infer c p n-x| < D+ε

variable {p q a b e : ℕ → ℝ} {x L c D K η w : ℝ}

theorem odd_unit (i : ℕ) : odd i ≤ 1 := (odd_le i).trans (tick_unit i)

/-- e is indexed by frequency minus one. The projection estimate on the
two doublets is the only input from quantum measurement. -/
theorem projection {j : ℕ → ℕ} (hj : Function.Injective j) (hij : ∀ i, 2*i ≤ j i)
    (hp : 3 ≤ w) (he : budget w e) (hn : ∀ i, 0 ≤ e i)
    (h : ∀ i, (p i-q i)^2 ≤ (e (2*i)+e (j i))/2) :
    cubic p q := by
  have h3 := (budget.cubic.mp (he.lower hp))
  have hi : Function.Injective (fun i : ℕ => 2*i) := by intro i j heq;dsimp at heq;omega
  unfold finiteCost at h3
  have hs := (h3.comp_injective hi).add (h3.comp_injective hj)
  apply Summable.of_nonneg_of_le (fun i => div_nonneg (sq_nonneg _) (pow_pos (odd_pos i) 3).le) _ hs
  intro i
  have hh : tick (2*i) = odd i := by simp [odd,tick]
  have ha : tick (j i) ≤ odd i := by
    rw [← hh]
    unfold tick;apply inv_anti₀ (by positivity)
    apply add_le_add_right;exact_mod_cast hij i
  dsimp only [Function.comp_apply]
  rw [hh]
  have hle : (p i-q i)^2 ≤ e (2*i)+e (j i) := by linarith [hn (2*i),hn (j i),h i]
  refine (div_le_div_of_nonneg_right hle (pow_pos (odd_pos i) 3).le).trans ?_
  rw [add_div]
  exact add_le_add_left (div_le_div_of_nonneg_left (hn (j i)) (pow_pos (tick_pos _) _)
    (pow_le_pow_left₀ (tick_pos _).le ha 3)) _

theorem recover (hc : 0 ≤ c) (hm : ∀ i, |read c (odd i) (q i) - x| ≤ D+K*(odd i)^2)
    (he : cubic p q) : floorAt c p x D := by
  let E := ∑' i, (p i-q i)^2/(odd i)^3
  have hn (i : ℕ) : 0 ≤ (p i-q i)^2/(odd i)^3 :=
    div_nonneg (sq_nonneg _) (pow_pos (odd_pos i) 3).le
  have hE : 0 ≤ E := tsum_nonneg hn
  have hs := odd_cubic.hasSum.tendsto_sum_nat
  have h₁ := (hs.const_mul K).div_atTop odd_diverges
  have h₂ := ((tendsto_const_nhds (x:=E)).div_atTop odd_diverges).sqrt
  have hl := (h₁.const_add D).add (h₂.const_mul c)
  simp only [Real.sqrt_zero,mul_zero,add_zero] at hl
  intro ε hε
  filter_upwards [odd_diverges.eventually (eventually_gt_atTop 0),
    hl.eventually_lt_const (by linarith : D < D+ε)] with n hu hv
  unfold cubic at he
  exact (error_bound odd_pos (S:=range n) hu hc hE (fun i _ => hm i)
    (he.sum_le_tsum _ (fun i _ => hn i))).trans_lt hv

theorem fixed_floor (hx : x ∈ Icc (0:ℝ) L) (hη : η ∈ Icc (0:ℝ) (1/2))
    (ha : ∀ i, |a i-1| ≤ η*(odd i)^2) (hb : ∀ i, |b i-1| ≤ η*(odd i/2)^2)
    (he : cubic p (fun i => avg (freq (odd i) x) (freq (odd i/2) x) (a i) (b i))) :
    floorAt 64 p x (40*η/3) :=
  recover (by norm_num) (fun i => narrow hx hη (odd_pos i) (odd_unit i) (ha i) (hb i)) he

theorem wide_floor (hx : x ∈ Icc (0:ℝ) L) (hη : η ∈ Icc (0:ℝ) (1/2))
    (ha : ∀ i, |a i-1| ≤ η*(odd i)^2) (hb : ∀ i, |b i-1| ≤ η*((odd i)^2/2)^2)
    (he : cubic p (fun i => avg (freq (odd i) x) (freq ((odd i)^2/2) x) (a i) (b i))) :
    floorAt 48 p x (8*η) :=
  recover (by norm_num) (fun i => wide hx hη (odd_pos i) (odd_unit i) (ha i) (hb i)) he

theorem ideal (hx : 0 ≤ x) (he : cubic p (fun i => meter (odd i) x)) :
    Tendsto (infer 64 p) atTop (𝓝 x) := by
  have hh := fixed_floor (a:=fun _ => 1) (b:=fun _ => 1) (L:=x) (η:=0)
    ⟨hx,le_rfl⟩ (by norm_num) (by simp) (by simp) he
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  simpa only [Real.dist_eq,mul_zero,zero_div,zero_add] using hh ε hε

theorem identifiable {y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : cubic p (fun i => meter (odd i) x)) (hf : cubic p (fun i => meter (odd i) y)) :
    x = y := tendsto_nhds_unique (ideal hx he) (ideal hy hf)

end ModularTime.Gowdy.Pair
