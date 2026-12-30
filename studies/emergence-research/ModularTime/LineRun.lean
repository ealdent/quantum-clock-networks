import ModularTime.LinePotential

noncomputable section
namespace ModularTime.HiddenLine
open Set Real Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {I : Type*} {S : Set H} {ε : ℝ}
  {P B : I → Test H}

def run (A : I → Test H) (l : List I) (x : H) :=
  l.foldl (fun y i => (A i).op y) x

theorem first (A : I → Test H) (i : I) (l : List I) (x : H) :
    run A (i::l) x = run A l ((A i).op x) := rfl

theorem good (c : ∀ i, Close S ε (P i) (B i)) {y : H} (s : y ∈ S)
    (a : ‖y‖ ≤ 1) (l : List I) : run B l y ∈ S ∧ ‖run B l y‖ ≤ 1 := by
  induction l generalizing y with
  | nil => exact ⟨s,a⟩
  | cons i l ih => exact ih ((c i).keep y s) (((B i).contracts _).trans a)

/-- A summed bound for a forward and a backward path. -/
theorem accumulate (c : ∀ i, Close S ε (P i) (B i)) (hε : 0 ≤ ε)
    {N : ℝ} (l : List I) (kl : l.length ≤ N)
    (x : H) {y z : H} (s : y ∈ S) (a : ‖y‖ ≤ 1) (t : z ∈ S) (b : ‖z‖ ≤ 1) :
    cost N 0 ε (run P l x) (run B l y) z ≤
      cost N l.length ε x y (run B l.reverse z) + l.length*(7*N*ε^2) := by
  induction l generalizing x y with
  | nil => simp [run]
  | cons i l ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at kl
    have q : (l.length : ℝ) ≤ N := by linarith
    obtain ⟨j,u⟩ := good c t b l.reverse
    have r := (c i).point (le_trans (by positivity) q) (by positivity) q hε x s a j u
    have w := ih q ((P i).op x) ((c i).keep y s) (((B i).contracts _).trans a)
    rw [first,first,List.reverse_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      show run B (l.reverse++[i]) z = (B i).op (run B l.reverse z) by
        simp [run,List.foldl_append]]
    linarith only [w,r]

/-- Uniform bound for one specified word. The constant does not depend
on the dimension, projections, spacing, or success probability. -/
theorem probability (c : ∀ i, Close S ε (P i) (B i)) (hε : 0 ≤ ε)
    (l : List I) {x : H} (s : x ∈ S) (a : ‖x‖ ≤ 1) :
    |‖run P l x‖^2-‖run B l x‖^2| ≤ 15*l.length*ε^2 := by
  by_cases nl : l = []
  · simp [nl,run]
  set N := (l.length : ℝ)
  have p : 0 < N := Nat.cast_pos.mpr (List.length_pos_iff.mpr nl)
  obtain ⟨ss,aa⟩ := good c s a l
  have b := accumulate c hε l (N := N) le_rfl x s a ss aa
  set u := run P l x
  set v := run B l x
  unfold cost at b
  rw [sub_self,norm_zero,inner_zero_left,abs_zero] at b
  have e : 2*N*|⟪u-v,v⟫_ℝ| + N*‖u-v‖^2 ≤ 15*N^2*ε^2 := by
    have x1 : ‖x‖^2 ≤ 1 := by nlinarith [norm_nonneg x]
    have z := mul_nonneg (show 0 ≤ N^2*ε^2 by positivity) (sq_nonneg ‖v‖)
    linarith only [b,mul_le_mul_of_nonneg_left x1 (show 0 ≤ N^2*ε^2 by positivity),
      z,
      mul_nonneg (show 0 ≤ N^2*ε^2 by positivity) (sq_nonneg ‖run B l.reverse v‖)]
  have f := norm_add_sq_real (u-v) v
  rw [sub_add_cancel] at f
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ p
    linarith only [e,congrArg (fun r => r*N) f,mul_le_mul_of_nonneg_right
      (neg_le_abs ⟪u-v,v⟫_ℝ) p.le,mul_nonneg p.le (sq_nonneg ‖u-v‖)]
  · apply le_of_mul_le_mul_right _ p
    linarith only [e,congrArg (fun r => r*N) f,mul_le_mul_of_nonneg_right
      (le_abs_self ⟪u-v,v⟫_ℝ) p.le]

end ModularTime.HiddenLine

