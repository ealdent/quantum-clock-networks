import GowdyUVEnergy
import Mathlib.Analysis.PSeries

/-!
# Summability on the integer tower and two-sided row estimates

There is one positive frequency k = n+1 per real harmonic tower.
Duplicating it for the cosine and sine sectors multiplies the
square sum by two. Neither claim concerns a zero mode.
-/

noncomputable section
namespace ADM.Gowdy.UV
open Filter
open scoped Topology
set_option maxHeartbeats 840000

def freq (n : ℕ) : ℝ := (n : ℝ) + 1
theorem freq_ge (n : ℕ) : 1 ≤ freq n := by unfold freq; simp
theorem freq_pos (n : ℕ) : 0 < freq n := zero_lt_one.trans_le (freq_ge n)
theorem freq_tendsto : Tendsto freq atTop atTop := by
  exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

def Square (M : ℝ → Step) : Prop := Summable (fun n : ℕ => ‖(M (freq n)).beta‖ ^ 2)

def Step.position (M : Step) := M.a^2 + M.b^2
def Step.velocity (M : Step) := M.c^2 + M.d^2

variable {s t k : ℝ}

theorem summable_excess (s : ℝ) : Summable (fun n => excess (freq n) s) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  have h' := ((summable_nat_add_iff 1).mpr h).mul_left (1/(4*s^2))
  refine h'.congr fun n => ?_
  push_cast
  unfold excess freq
  rw [div_mul_div_comm, one_mul]
  congr 1
  ring

theorem scaled_summable (hs : 0 < s) (ht : 0 < t) :
    Summable (fun n => ‖(scaled (freq n) s t).beta‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => beta_bound (freq_pos n) hs ht)
    ((summable_excess (min s t)).div_const 2)

theorem scaled_square (hs : 0 < s) (ht : 0 < t) : Square (fun k => scaled k s t) := by
  have h := scaled_summable hs ht
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    (h.mul_right (∑' n, ‖(scaled (freq n) s t).beta‖))
  rw [sq]
  exact mul_le_mul_of_nonneg_left (h.le_tsum n (fun _ _ => norm_nonneg _)) (norm_nonneg _)

theorem row_bounds {M : Step} {ε : ℝ} (h : M.contracts ε) (he : 0 ≤ ε) :
    M.position ≤ 1+ε ∧ M.velocity ≤ 1+ε := by
  have a := h M.a M.b
  have c := h M.c M.d
  unfold Step.top Step.bot at a c
  unfold Step.position Step.velocity
  constructor
  · by_contra! hn
    nlinarith only [a, mul_nonneg he (sq_nonneg M.b), sq_nonneg (M.c*M.a + M.d*M.b),
      mul_pos (show 0 < M.a^2+M.b^2 by linarith) (sub_pos.mpr hn)]
  · by_contra! hn
    nlinarith only [c, mul_nonneg he (sq_nonneg M.d), sq_nonneg (M.a*M.c + M.b*M.d),
      mul_pos (show 0 < M.c^2+M.d^2 by linarith) (sub_pos.mpr hn)]

theorem rows_upper (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    (scaled k s t).position ≤ 1+excess k (min s t) ∧
    (scaled k s t).velocity ≤ 1+excess k (min s t) := by
  rcases le_total s t with h|h
  · rw [min_eq_left h]
    exact row_bounds (scaled_contracts hk hs h) (excess_nonneg _ _)
  · rw [min_eq_right h, scaled_reverse hk ht hs]
    obtain ⟨hu,hv⟩ := Step.column_bounds (scaled_contracts hk ht h)
    simp only [Step.position, Step.velocity, Step.adj, neg_sq]
    constructor <;> linarith [excess_nonneg k t]

theorem position_bounds (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    1 ≤ (scaled k s t).position * (1+excess k (min s t)) ∧
    (scaled k s t).position ≤ 1+excess k (min s t) := by
  obtain ⟨ha,hb⟩ := rows_upper hk hs ht
  let M := scaled k s t
  have h : M.position * M.velocity = M.det^2 + (M.a*M.c+M.b*M.d)^2 := by
    unfold Step.det Step.position Step.velocity
    ring
  have hd : M.det = 1 := scaled_det hk hs ht
  refine ⟨?_, ha⟩
  calc
    1 ≤ M.position * M.velocity := by rw [h, hd, one_pow]; exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by unfold Step.position; positivity)

theorem position_pos (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) : 0 < (scaled k s t).position := by
  apply pos_of_mul_pos_left (zero_lt_one.trans_le (position_bounds hk hs ht).1)
  exact add_nonneg zero_le_one (excess_nonneg _ _)

theorem position_limit (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n => (scaled (freq n) s t).position) atTop (𝓝 1) := by
  have h := (summable_excess (min s t)).tendsto_atTop_zero
  have h1 : Tendsto (fun n => 1+excess (freq n) (min s t)) atTop (𝓝 1) := by
    simpa using h.const_add 1
  have h2 := h1.inv₀ one_ne_zero
  rw [inv_one] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h1 (fun n => ?_)
    (fun n => (position_bounds (freq_pos n) hs ht).2)
  rw [← one_div]
  exact (div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (excess_nonneg _ _))).mpr
    (position_bounds (freq_pos n) hs ht).1

#print axioms freq_tendsto
#print axioms summable_excess
#print axioms scaled_summable
#print axioms scaled_square
#print axioms row_bounds
#print axioms rows_upper
#print axioms position_bounds
#print axioms position_pos
#print axioms position_limit

end ADM.Gowdy.UV
