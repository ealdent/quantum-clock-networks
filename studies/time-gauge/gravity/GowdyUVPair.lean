import GowdyUVPhase

/-!
# A lower bound in the original fixed complex structure

The real part of β suffices, regardless of the reference ρ. Since the
leading cosine may vanish at a given frequency, the estimate pairs k
with 2k. Both belong to the integer tower whenever k does.
-/

noncomputable section
namespace ADM.Gowdy.UV
open Real Set Filter
open scoped Topology
set_option maxHeartbeats 840000

def cost (s t : ℝ) := |s-t| * phaseBound s t + t * excess 1 s + sizeBound s

variable {ρ k s t : ℝ}

theorem cost_pos (s : ℝ) (ht : 0 < t) : 0 < cost s t := by
  have hb := size_pos s
  have he := excess_nonneg 1 s
  unfold cost phaseBound
  positivity

theorem real_error (hk : 1 ≤ k) (hs : 0 < s) (ht : 0 < t) :
    |realPart (scaled k s t) k s t - (s-t)*(scaled k s t).a| ≤
      (t * excess 1 (min s t) + sizeBound (min s t)) / k := by
  let M := scaled k s t
  have hk' := zero_lt_one.trans_le hk
  have h : |M.a-M.d| ≤ excess 1 (min s t) / k := by
    refine M.beta_real.trans ?_
    exact (by linarith [beta_bound hk' hs ht, excess_le hk (lt_min hs ht)] :
      2*‖(scaled k s t).beta‖ ≤ excess 1 (min s t)/k)
  have e : realPart M k s t - (s-t)*M.a = t*(M.a-M.d) + M.b/k := by unfold realPart; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos ht, abs_div, abs_of_pos hk', add_div, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h ht.le)
    (div_le_div_of_nonneg_right (entry_bound hk hs ht).2.1 hk'.le)

theorem cosine_control (ρ : ℝ) (hk : 1 ≤ k) (hs : 0 < s) (hst : s ≤ t) :
    |s-t| * |cos (k*(t-s))| ≤
      2*√s*√t * ‖(raw ρ k s t).beta‖ + cost s t / k := by
  let M := scaled k s t
  have hk' := zero_lt_one.trans_le hk
  have ht := hs.trans_le hst
  have e := Complex.abs_re_le_norm (raw ρ k s t).beta
  rw [raw_re ρ hk' hs ht, abs_div, abs_of_pos (by positivity : 0 < 2*√s*√t),
    div_le_iff₀ (by positivity), mul_comm] at e
  have d := real_error hk hs ht
  rw [min_eq_left hst] at d
  have p := mul_le_mul_of_nonneg_left (phase_bound hk hs hst) (abs_nonneg (s-t))
  rw [← abs_mul] at p
  rw [← abs_mul]
  have q : (s-t) * cos (k*(t-s)) = realPart M k s t -
      (realPart M k s t - (s-t)*M.a) - (s-t)*(M.a - cos (k*(t-s))) := by ring
  rw [q]
  refine (abs_sub _ _).trans (le_trans (add_le_add_right (abs_sub _ _) _) ?_)
  unfold cost
  dsimp only [M]
  linear_combination e + d + p

private theorem cosine_pair (θ : ℝ) : 1 ≤ 2*|cos θ| + |cos (2*θ)| := by
  rw [Real.cos_two_mul]
  have h := mul_le_of_le_one_right (abs_nonneg (cos θ)) (abs_cos_le_one θ)
  rw [← sq,sq_abs] at h
  linarith [neg_le_abs (2*cos θ ^ 2 - 1)]

theorem pair_bound (ρ : ℝ) (hk : 1 ≤ k) (hs : 0 < s) (hst : s ≤ t) :
    |s-t| ≤ 4*√s*√t * (‖(raw ρ k s t).beta‖ + ‖(raw ρ (2*k) s t).beta‖) +
      3 * cost s t / k := by
  have a := cosine_control ρ hk hs hst
  have b := cosine_control ρ (show 1 ≤ 2*k by linarith) hs hst
  rw [mul_assoc 2 k] at b
  have e := mul_le_mul_of_nonneg_left (cosine_pair (k*(t-s))) (abs_nonneg (s-t))
  have h := cost_pos s (hs.trans_le hst)
  have he : 0 ≤ cost s t / k := div_nonneg h.le (by linarith)
  rw [show cost s t / (2*k) = (cost s t/k)/2 by ring] at b
  have hd : 0 ≤ √s*√t * ‖(raw ρ (2*k) s t).beta‖ := by positivity
  linear_combination e + 2 * a + b + he / 2 + 2 * hd

theorem pair_lower (ρ : ℝ) (hk : 1 ≤ k) (hs : 0 < s) (hst : s ≤ t)
    (hcut : 6 * cost s t ≤ |s-t| * k) :
    |s-t| / (8*√s*√t) ≤ ‖(raw ρ k s t).beta‖ + ‖(raw ρ (2*k) s t).beta‖ := by
  have hk' := zero_lt_one.trans_le hk
  have ht := hs.trans_le hst
  have e : 3*cost s t / k ≤ |s-t|/2 := by
    rw [div_le_iff₀ hk']
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith [pair_bound ρ hk hs hst]

#print axioms real_error
#print axioms cosine_control
#print axioms pair_bound
#print axioms pair_lower

end ADM.Gowdy.UV
