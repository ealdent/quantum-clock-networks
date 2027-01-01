import ModularTime.AreaLocalProjection

/-! A quantitative small-excess lower bound valid also when the cut
moves. No assumption that the cost is already of the expected order. -/
noncomputable section
namespace ModularTime.Gowdy.LocalClock
open Real Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1150000

def ratio (p q s M E : ℝ) := M*E/(p*q*s^2)
def loss (p q s M g t : ℝ) := t/s+√(p*q)*s/(2*g*M)

variable {p q s M g E t c : ℝ}

theorem onset_bound (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hm : 0 < M) (hg : 0 < g) (ht : 0 ≤ t) (he : 0 ≤ E)
    (h : s ≤ t+√(M*E/(p*q))+E/(2*√(p*q)*g)) :
    1-2*loss p q s M g t ≤ ratio p q s M E := by
  have hl : 0 ≤ loss p q s M g t := by unfold loss; positivity
  by_cases h1 : 1 ≤ ratio p q s M E
  · linarith
  have hu : E ≤ p*q*s^2/M := by
    unfold ratio at h1
    rw [le_div_iff₀ hm,mul_comm]
    linarith only [(div_lt_one (by positivity : 0 < p*q*s^2)).mp (lt_of_not_ge h1)]
  have hr : √(M*E/(p*q)) = s*√(ratio p q s M E) := by
    rw [ratio, show M*E/(p*q*s^2)=M*E/(p*q)/s^2 by field_simp,
      Real.sqrt_div (show 0 ≤ M*E/(p*q) by positivity),Real.sqrt_sq hs.le]
    field_simp
  have he' := div_le_div_of_nonneg_right hu
    (by positivity : 0 ≤ 2*√(p*q)*g)
  have hid : t+p*q*s^2/M/(2*√(p*q)*g) = s*loss p q s M g t := by
    have hq' := Real.sqrt_pos.mpr (show 0 < p*q by positivity)
    unfold loss
    field_simp
    have hk := Real.sq_sqrt (show 0 ≤ p*q by positivity)
    linarith only [congrArg (fun z : ℝ => s^2*z) hk]
  have h2 : 1 ≤ loss p q s M g t + √(ratio p q s M E) := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [hr,h,he',hid]
  have h0 : 0 ≤ ratio p q s M E := by unfold ratio; positivity
  linarith only [h2,Real.sq_sqrt h0,sq_nonneg (1-√(ratio p q s M E))]

theorem onset_projection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y u v : H} {a b : ℝ} (hp : 0 < p) (hq : 0 < q) (htot : p+q=1)
    (hs : 0 < s) (hm : 0 < M) (hg : 0 < g) (ht : 0 ≤ t)
    (h : ⟪x,y⟫_ℝ ≤ c+t) (hr : c+s ≤ ⟪x+u,y+v⟫_ℝ)
    (hu : g*‖u‖^2 ≤ a) (hv : g*‖v‖^2 ≤ b)
    (hx : ⟪u,y⟫_ℝ ≤ √M*√a) (hy : ⟪x,v⟫_ℝ ≤ √M*√b) :
    1-2*loss p q s M g t ≤ ratio p q s M (mean p q a b) := by
  have ha := (mul_nonneg hg.le (sq_nonneg _)).trans hu
  have hb := (mul_nonneg hg.le (sq_nonneg _)).trans hv
  apply onset_bound hp hq hs hm hg ht (by unfold mean; positivity)
  linarith only [hr,band_overlap hp hq htot hg hm.le h hu hv hx hy]

theorem onset_limit {d r W : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hw : Tendsto W atTop (𝓝 1)) (hl : ∀ᶠ n in atTop, 1-2*d n ≤ r n)
    (hu : ∀ᶠ n in atTop, r n ≤ W n) : Tendsto r atTop (𝓝 1) := by
  have hh := (hd.const_mul 2).const_sub 1
  rw [mul_zero,sub_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hh hw hl hu

end ModularTime.Gowdy.LocalClock
