import Formal.ClockEventCovariance

/-!
Report just the difference written by the intervention.
Every subset of possible differences gives a yes-or-no
question with the same density along all rows and columns.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (r : Y → ℂ) (h : weight r = 1)
variable (M : ZMod d → Operator (Space d X × Y)) (ε : ℝ) (b : 0 ≤ ε)
def lag (q : Choice d) := q.1 - q.2
def score := (∑ q, outcome L (M (lag q)) r q)/(d:ℝ)^2
def answers (S : Finset (ZMod d)) (q : Choice d) := tick S (lag q)
variable (S : Finset (ZMod d))
theorem same_density : regular (answers S) (fraction d S.card) := by
  have g := tick_sum S
  rw [regular,fraction,mul_div_cancel₀ _ pos_d.ne']
  exact ⟨fun y => (Equiv.sum_comp (Equiv.subRight y) (tick S)).trans g,
    fun x => (Equiv.sum_comp (Equiv.subLeft x) (tick S)).trans g⟩

omit [NeZero d] in
theorem lag_bit : bit (answers S) := fun _ => tick_bit _ _

theorem lag_sum (q : Choice d) : answer L r M S q =
    ∑ i, tick S i * outcome L (M i) r q := by
  let u := Apparatus.product (sharpState L q) r
  have g : ∑ i ∈ S, dot u (M i u) = dot u ((∑ i ∈ S, M i) u) := by
    rw [LinearMap.sum_apply,dot]
    simp only [dot,sum_apply,mul_sum]
    exact sum_comm
  simp only [tick,ite_mul,one_mul,zero_mul,sum_ite_mem,univ_inter,answer,outcome,
    Apparatus.mean,← Complex.re_sum]
  exact congrArg Complex.re g.symm

include h in
theorem normal (n : ∑ i, M i = 1) (q : Choice d) :
    ∑ i, outcome L (M i) r q = 1 := by
  have g := lag_sum L r M univ q
  simp only [tick,mem_univ,if_true,one_mul] at g
  rw [← g,answer,n,outcome,Apparatus.mean,Module.End.one_apply,dot_self,Complex.ofReal_re,
    Apparatus.mass_product,sharp_weight,h,one_mul]

include h in
theorem score_upper (e : ∀ i, Apparatus.Effect (M i)) : score L r M ≤ 1 := by
  have z := pos_d (d:=d)
  rw [score,div_le_iff₀ (by positivity),one_mul]
  have a := sum_le_sum (s:=univ) (fun q _ => (range_of L r _ (e (lag q)) h q).2)
  simpa only [sum_const,card_univ,nsmul_eq_mul,all_real,mul_one] using a

end ClockNetwork.Event
