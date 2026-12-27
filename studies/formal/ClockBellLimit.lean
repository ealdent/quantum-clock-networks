import Formal.ClockPeak
import Formal.ClockWallLimit

/-!
Both local flags have frequency tending to one third. The Bell
violation persists as the ring grows, including approximate states
with vanishing fourth-power scaled excess energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

open Filter Topology

def frequency (k x : ℝ) :=
  ((1-k*x)^3 - (1-k*x)*x^2) / (3*(1-x+2*x^2))

theorem frequency_eq (m n k : ℕ) (p : 0 < n) (s : m + k = n) :
    ((m+1).choose 3:ℝ) / casesCount n = frequency k (1/n) := by
  have a : (m:ℝ) + k = n := by exact_mod_cast s
  have m1 : (m:ℝ) = n - k := by linarith
  have d : (n:ℝ) ≠ 0 := by positivity
  have t : ((m+1).choose 3:ℝ) = ((m:ℝ)^3-m)/6 := by linarith [choose_three m]
  have b : (casesCount n : ℝ) = n * ((n:ℝ)^2 - n + 2) / 2 := by linarith [cases_real n]
  rw [t,b,frequency,m1]
  have g := denom_pos (n:ℝ)
  have r : 0 < 1-1/(n:ℝ)+2*(1/(n:ℝ))^2 := by
    nlinarith [sq_nonneg (1/(n:ℝ)-1/2)]
  field_simp
  ring

theorem frequency_limit (k : ℝ) :
    Tendsto (fun n : ℕ => frequency k (1/n)) atTop (𝓝 (1/3)) := by
  have d : ContinuousAt (frequency k) 0 := by unfold frequency; fun_prop (disch := norm_num)
  have a := d.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
  simpa [Function.comp_def,frequency] using a

theorem first_limit : Tendsto oneP atTop (𝓝 (1/3)) := by
  refine (frequency_limit 1).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n k
  have a := frequency_eq (n-1) n 1 (by omega) (by omega)
  rw [Nat.sub_add_cancel k,Nat.cast_one] at a
  exact a.symm

theorem second_limit : Tendsto twoP atTop (𝓝 (1/3)) := by
  refine (frequency_limit 2).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n k
  have a := frequency_eq (n-2) n 2 (by omega) (by omega)
  rw [show n-2+1 = n-1 by omega,Nat.cast_ofNat] at a
  exact a.symm

def limitScore := 2 + 2*(Real.sqrt 2 - 1)/3

theorem persistent : 2 < limitScore := by
  rw [limitScore]
  have k : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  linarith

theorem peak_limit : Tendsto peak atTop (𝓝 limitScore) := by
  have a : ContinuousAt (fun x : ℝ × ℝ => 2 * (1 - x.1 + radial x.1 x.2)) (1/3,1/3) := by
    unfold radial; fun_prop
  have k := a.tendsto.comp (first_limit.prodMk_nhds second_limit)
  have b : radial (1/3) (1/3) = Real.sqrt 2 / 3 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),div_pow (Real.sqrt 2),Real.sq_sqrt (by norm_num)]; ring
  change Tendsto peak atTop (𝓝 (2 * (1-1/3+radial (1/3) (1/3)))) at k
  rw [b,show (2:ℝ)*(1-1/3+Real.sqrt 2/3) = limitScore by unfold limitScore; ring] at k
  exact k

variable {N Q : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)] [∀ k, NeZero (Q k)]
variable (growth : Tendsto N atTop atTop)
    (e : ∀ k, (N k : ZMod (Q k)) ≠ 0) (i : ∀ k, ZMod (N k))
    (u : ∀ k, Psi (N k) (Q k)) (p : ∀ k, weight (u k) = 1)
    (small : Tendsto (fun k => (N k:ℝ)^4 * localEnergy (fair _) (u k)) atTop (𝓝 0))

include growth e p small

theorem robust_limit :
    Tendsto (fun k => Bell.score (setup (i k) (best (N k))) (u k)) atTop (𝓝 limitScore) := by
  let err k := Bell.score (setup (i k) (best (N k))) (u k) - peak (N k)
  have a : Tendsto (fun k => (N k:ℝ)^4 * (64 * localEnergy (fair _) (u k))) atTop (𝓝 0) := by
    have t := small.const_mul (64:ℝ)
    rw [mul_zero] at t
    exact t.congr' (Eventually.of_forall fun k => by ring)
  have b := Wall.accuracy_limit growth (err:=err) (fun k => ?_) a
  · have t := b.add (peak_limit.comp growth)
    simpa only [err,Function.comp_apply,sub_add_cancel,zero_add] using t
  have t := robust (i k) (best (N k)) (e k) (u k) (p k)
  rw [best_score,mul_assoc,mul_left_comm] at t
  exact t

theorem eventual :
    ∀ᶠ k in atTop, 2 < Bell.score (setup (i k) (best (N k))) (u k) :=
  (robust_limit growth e i u p small).eventually (lt_mem_nhds persistent)

end ClockNetwork.Fresh
