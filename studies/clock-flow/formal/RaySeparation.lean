import ClockFlow.RayMass

/-! A ray phase moves every proper tensor factor by at least a
specified multiple of the chord between the two phases. -/
noncomputable section
namespace ClockFlow.PhaseOrbit
open Static Finset
open scoped ComplexConjugate
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B]

def ray (i : I) (t : ℝ) (j : I) := if i=j then t else 0

theorem opposite (t s : ℝ) : ‖phase (-t) - phase (-s)‖ = ‖phase t - phase s‖ := by
  have h (r : ℝ) : phase (-r) = conj (phase r) := by
    simp [phase,← Complex.exp_conj]
  rw [h,h,← map_sub,RCLike.norm_conj]

variable (T : Basis I A B)

theorem ray_entry (i : I) (t s : ℝ) (u v : Cell I) :
    (strip i T.panel u v + strip i T.panel v u +
      strip i T.panel u.swap v.swap + strip i T.panel v.swap u.swap) * ‖phase t - phase s‖^2 ≤
    ‖turn T.panel (ray i t) u v - turn T.panel (ray i s) u v‖^2 := by
  have h : ‖T.panel v u‖ = ‖T.panel u v‖ := by rw [T.herm,RCLike.norm_conj]
  simp only [strip,T.both_swap,RCLike.norm_conj,h,Prod.fst_swap,Prod.snd_swap,
    turn,← mul_sub,norm_mul,mul_pow,weight,ray]
  have bit (j : I) : (i=j) = True ∨ (i=j) = False := by
    by_cases w : i=j <;> simp [w]
  rcases bit u.1 with a|a <;> rcases bit u.2 with b|b <;>
    rcases bit v.1 with c|c <;> rcases bit v.2 with d|d <;>
    simp [Ne,a,b,c,d,opposite] <;> positivity

theorem ray_move (i : I) (t s : ℝ) :
    2*mass i T.panel * ‖phase t - phase s‖^2 ≤
    gapSq (turn T.panel (ray i t)) (turn T.panel (ray i s)) := by
  have h := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ =>
    ray_entry T i t s u v
  have g : ∑ u : Cell I, ∑ v : Cell I, strip i T.panel u.swap v.swap = mass i T.panel := by
    unfold mass
    simp_rw [← Equiv.prodComm_apply (α := I) (β := I)]
    rw [Equiv.sum_comp (Equiv.prodComm I I) (fun u => ∑ v, strip i T.panel u
      ((Equiv.prodComm I I) v))]
    exact sum_congr rfl fun u _ => Equiv.sum_comp (Equiv.prodComm I I) (strip i T.panel u)
  simp only [← sum_mul,sum_add_distrib] at h
  rw [sum_comm (f := fun (u v : Cell I) => strip i T.panel v.swap u.swap),
    sum_comm (f := fun u v => strip i T.panel v u),g] at h
  unfold mass at h
  unfold gapSq mass
  linarith only [h]

def coeff (i : I) :=
  2*(((Fintype.card A:ℝ)-1)*(Fintype.card B-1)+2*(1-T.part (i,i))^2)/(Fintype.card I:ℝ)^2

theorem separation (a : 2 ≤ Fintype.card A) (b : 2 ≤ Fintype.card B) (i : I) (t s : ℝ) :
    coeff T i * ‖phase t - phase s‖^2 ≤
    gapSq (turn T.panel (ray i t)) (turn T.panel (ray i s)) := by
  apply le_trans _ (ray_move T i t s)
  rw [coeff,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (T.mass_lb a b i)
    (by norm_num)) (sq_nonneg _)

end ClockFlow.PhaseOrbit
