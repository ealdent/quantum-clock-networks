import ModularTime.AreaEarlyThreshold

/-! Connect arbitrary mode solutions in physical area to the
unit-frequency cost and prove the threshold for their domains. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology Cov WKB
set_option maxHeartbeats 1250000

def waveState (w : Waves) (t : ℝ) (n : ℕ) := moment (w n) t
def groundState (t : ℝ) (n : ℕ) := moment transported (productAt t n)
def instantState (t : ℝ) (n : ℕ) := instantaneous 1 (productAt t n)
def conserved (w : Waves) (n : ℕ) := (groundState 1 n).loss (waveState w 1 n)
def excitation (w : Waves) (t : ℝ) (n : ℕ) := (w n).excess t
def groundCost (t : ℝ) (n : ℕ) := transported.excess (productAt t n)

variable {s t p : ℝ}

theorem rate_rescale (t : ℝ) (n : ℕ) :
    rate 1 (productAt t n) = rate (tick n) t := by
  rw [show productAt t n = t/tick n by simp [productAt,tick,mul_comm],rate,rate,rescale_q]

theorem ground_rescale (t : ℝ) (n : ℕ) :
    groundState t n = orbit (tick_pos n) t := by
  unfold groundState
  rw [show productAt t n = t/tick n by simp [productAt,tick,mul_comm]]
  rfl

theorem conserved_at (w : Waves) (ht : 0 < t) (n : ℕ) :
    (groundState t n).loss (waveState w t n) = conserved w n := by
  rw [conserved,ground_rescale,ground_rescale]
  exact pair_conserved (transportedAt (tick_pos n)) (w n) ht one_pos

theorem fee_at (w : Waves) (ht : 0 < t) :
    fee t (waveState w t) = fun n : ℕ => ((n:ℝ)+1)*conserved w n := by
  funext n
  exact congrArg (fun x => ((n:ℝ)+1)*x) (conserved_at w ht n)

theorem excitation_at (w : Waves) (t : ℝ) (n : ℕ) :
    (instantState t n).loss (waveState w t n) = excitation w t n := by
  rw [instantState,instantaneous,rate_rescale]
  exact instantaneous_cost (w n) _

theorem conserved_nonneg (w : Waves) (n : ℕ) : 0 ≤ conserved w n :=
  nonneg (transported_ground (product_pos one_pos n)) (physical (w n) one_pos)

theorem product_high (ht : 0 < t) : Tendsto (productAt t) atTop atTop :=
  (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (a:=(n:ℝ)) zero_le_one)
    tendsto_natCast_atTop_atTop).atTop_mul_const ht

theorem cost_high (ht : 0 < t) :
    Tendsto (fun n => groundCost t n/(tick n)^6) atTop (𝓝 (1/64/t^6)) := by
  refine ((ground_gap_high.comp (product_high ht)).div_const (t^6)).congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply,groundCost,productAt,tick]
  field_simp

theorem cost_small (ht : 0 < t) : Tendsto (groundCost t) atTop (𝓝 0) := by
  have h := (cost_high ht).mul (small_tick.pow 6)
  norm_num at h
  apply h.congr'
  filter_upwards with n
  exact div_mul_cancel₀ _ (pow_pos (tick_pos n) _).ne'

theorem ground_budget (ht : 0 < t) : budget p (groundCost t) ↔ p < 5 := by
  rw [budget.leading (f:=groundCost t) (by decide : 0 < 6) (by positivity)
    (fun n => transported.nonnegative (product_pos ht n)) (cost_high ht)]
  norm_num
  constructor <;> intro h <;> linarith

theorem wave_domains (w : Waves) (ht : 0 < t) :
    (p < 5 → (budget p (conserved w) ↔ budget p (excitation w t))) ∧
    (budget p (conserved w) → budget p (excitation w t) → p < 5) := by
  have hh : ∀ n, (groundState t n).ground := fun n => transported_ground (product_pos ht n)
  have h : (fun n => (groundState t n).loss (instantState t n)) = groundCost t :=
    funext (fun _ => ground_at _)
  have hu := domains (p:=p) (Y:=waveState w t) (W:=instantState t) hh
    (fun n => instantaneous_ground 1 (productAt t n)) (fun n => physical (w n) ht)
    (by simp_rw [show ∀ n, (groundState t n).loss (instantState t n) = groundCost t n from
      fun n => congrFun h n];exact (cost_small ht).eventually (ge_mem_nhds zero_lt_one))
  unfold domain at hu
  rw [h,ground_budget ht] at hu
  simp_rw [conserved_at w ht,excitation_at] at hu
  exact ⟨hu.1,fun a b => Classical.byContradiction fun hn => hu.2 hn ⟨a,b⟩⟩

end ModularTime.Gowdy.Early
