import Formal.ClockPairBound
import Formal.ClockLogScale

/-!
A finite robustness certificate for the smallest violating size.
To handle arbitrary preparations and finite ensembles, also give a
global bound with a looser absolute constant.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped Real
open Readout
omit [NeZero n] [Fact (2 < n)] [NeZero q] in
theorem score_range {A : Type} [Fintype A] (T : Bell.Test A) (v : A → ℂ) (h : weight v = 1) :
    -1 ≤ Bell.avg T v ∧ Bell.avg T v ≤ 1 := by
  obtain ⟨a,b⟩ := Bell.conserved T v
  have c := positive (Bell.yes T v)
  have d := positive (Bell.no T v)
  constructor <;> linarith

variable (e : (n:ZMod q) ≠ 0) (S : Split n) (u : Wave n q)

theorem whole (p : weight u = 1) : (reading S u - signal n)^2 ≤ 32 := by
  have d := (OrderBell.unit u).trans p
  have r := score_range (Bell.test (Z S)) _ d
  have s := score_range (Bell.test (X S)) _ d
  rw [observe_Z] at r
  rw [observe_X] at s
  have g : 3 ≤ (n:ℝ) := by exact_mod_cast (show 3 ≤ n from (Fact.out : 2 < n))
  have b : (n:ℝ) ≤ Circle.multiplicity n := by
    unfold Circle.multiplicity; nlinarith [choose_two n]
  have h := multiplicity_pos n
  have a : (n:ℝ) / Circle.multiplicity n ≤ 1 := (div_le_one h).mpr b
  have f : 2 / Circle.multiplicity n ≤ 1 := (div_le_one h).mpr (by linarith)
  have k : 0 ≤ 2 / Circle.multiplicity n := by positivity
  have l : 0 ≤ (n:ℝ) / Circle.multiplicity n := by positivity
  rw [reading_eq,reference,← mul_sub,mul_pow,Real.sq_sqrt (by norm_num)]
  let x := signs S (attach u) + overlap S (attach u) - (zzRate n + xxRate n)
  have dx : -4 ≤ x ∧ x ≤ 4 := by unfold x zzRate xxRate; constructor <;> linarith
  change 2*x^2 ≤ 32
  nlinarith [mul_nonneg (sub_nonneg.mpr dx.1) (sub_nonneg.mpr dx.2)]

include e
theorem global_estimate (p : weight u = 1) :
    (reading S u - signal n)^2 ≤ 128 * scaled u := by
  by_cases h : scaled u ≤ 1/4
  · nlinarith [robust e S u p h,sq_nonneg (reading S u - signal n)]
  linarith [whole S u p]

theorem ensemble {A : Type} [Fintype A] (μ : A → ℝ) (a : ∀ i, 0 ≤ μ i) (h : ∑ i, μ i = 1)
    (v : A → Wave n q) (p : ∀ i, weight (v i) = 1) :
    ((∑ i, μ i * reading S (v i)) - signal n)^2 ≤
      128 * scale n * ∑ i, μ i * Wall.energy (fixed (graph n)) (v i) := by
  let x := (∑ i, μ i * reading S (v i)) - signal n
  have b (i) : μ i * (2*x*reading S (v i) - 2*x*signal n - x^2) ≤
      μ i * (128 * scale n * Wall.energy (fixed (graph n)) (v i)) := by
    refine mul_le_mul_of_nonneg_left ?_ (a i)
    have r := global_estimate e S (v i) (p i)
    rw [scaled] at r
    nlinarith [sq_nonneg (x - (reading S (v i) - signal n))]
  have d := sum_le_sum (s:=univ) fun i _ => b i
  simp only [mul_sub,mul_left_comm (μ _) (2*x) (reading S _),
    mul_left_comm (μ _) (128*scale n),sum_sub_distrib,← sum_mul,← mul_sum,h,one_mul] at d
  unfold x at d
  linarith

omit [NeZero n] [Fact (2 < n)] e in
section
local instance : Fact (2 < 6) := ⟨by decide⟩

theorem sixth (k : ((6:ℕ):ZMod q) ≠ 0) (T : Split 6) (v : Wave 6 q) (p : weight v = 1)
    (h : Wall.energy (fixed (graph 6)) v ≤ 1/110000) : 2 < reading T v := by
  have c : scale 6 = 148/3 := by
    norm_num [scale,Circle.multiplicity,Nat.choose,height,Finset.sum_range_succ]
  have d : scaled v ≤ 1/4 := by rw [scaled,c]; linarith
  have r := robust k T v p d
  rw [scaled,c,six] at r
  have z : (14142:ℝ)/10000 < √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  by_contra! l
  nlinarith [sq_nonneg ((reading T v - 3*√2/2) + 1213/10000)]

end

end ClockNetwork.Layer
