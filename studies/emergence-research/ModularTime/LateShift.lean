import ModularTime.LateEntry

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


def perturb (z w : SeqR) (j : ℕ) := ∑' k, w k * entry z j k
def budgetRow (j k : ℕ) := inv2 k + gap2 j k + if k = j then 2 else 0

theorem row_series (j : ℕ) : Summable (budgetRow j) ∧ ∑' k, budgetRow j k ≤ 7 := by
  let s (k : ℕ) := if k = j then (2:ℝ) else 0
  have z : HasSum s 2 := by
    have e := hasSum_single j (f := s) (fun k h => by simp [s,h])
    simpa [s] using e
  have b := count_inv2.summable
  have c := gap2_sum j
  refine ⟨(b.add c).add z.summable,?_⟩
  unfold budgetRow
  rw [(b.add c).tsum_add z.summable,b.tsum_add c,z.tsum_eq]
  linarith [inv2_cost,gap2_cost j]

variable {z w v y : SeqR} {r b : ℝ}

theorem Narrow.rowcost (h : Narrow z) (w : Ball v r) (j k : ℕ) :
    ‖v k * entry z j k‖ ≤ (r * (inv2 j/32)) * budgetRow j k := by
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul_of_nonneg_right (w k) (abs_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.row j k) w.pos

theorem Narrow.entrysum (h : Narrow z) (w : Ball v r) (j : ℕ) :
    Summable (fun k => v k * entry z j k) :=
  ((row_series j).1.mul_left _).of_norm_bounded (h.rowcost w j)

theorem Narrow.error (h : Narrow z) (w : Ball v r) :
    Ball (perturb z v) (7/32*r) := by
  intro j
  have s := (row_series j).1
  have a := (h.entrysum w j).norm
  rw [perturb,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm a).trans
    ((a.tsum_le_tsum (h.rowcost w j) (s.mul_left _)).trans ?_)
  rw [s.tsum_mul_left]
  have g := mul_le_mul_of_nonneg_left (row_series j).2 (mul_nonneg w.pos
    (div_nonneg (inv2_pos j).le (show (0:ℝ) ≤ 32 by norm_num)))
  exact g.trans_eq (by ring)

theorem Narrow.subtract (h : Narrow z) (u : Ball v r) (g : Ball w b) :
    perturb z v - perturb z w = perturb z (v-w) := by
  funext j
  rw [Pi.sub_apply,perturb,perturb,← (h.entrysum u j).tsum_sub (h.entrysum g j)]
  simp [perturb,sub_mul]

theorem Narrow.identity (h : Narrow z) (u : Ball v r) (j : ℕ) :
    coef j (wave v (shifted z)) = v j + perturb z v j := by
  have b := (coef_wave u.sum (shifted z) j).sub (h.entrysum u j).hasSum
  have d : (fun k => v k * coef j (tone (shifted z k)) - v k * entry z j k) =
      fun k => if k = j then v j else 0 := by
    funext k
    by_cases e : k = j
    · simp [e,entry];ring
    simp [entry,e]
  change HasSum (fun k => v k * coef j (tone (shifted z k)) - v k * entry z j k)
    (coef j (wave v (shifted z)) - perturb z v j) at b
  rw [d] at b
  have u := b.tsum_eq
  rw [tsum_eq_single j (fun k hk => if_neg hk),if_pos rfl] at u
  linarith

theorem Narrow.solve (h : Narrow z) (u : Ball y r) :
    ∃ w, Ball w (32/25*r) ∧ ∀ j, coef j (wave w (shifted z)) = y j := by
  let F := fun x => y-perturb z x
  have i (x : SeqR) (s : Ball x (32/25*r)) : Ball (F x) (32/25*r) :=
    (u.sub (h.error s)).mono (by linarith)
  have l (x x' : SeqR) (a : Ball x (32/25*r)) (c : Ball x' (32/25*r))
      (d : ℝ) (e : Ball (x-x') d) : Ball (F x-F x') (1/2*d) := by
    intro j
    have t := (h.error e).mono (show 7/32*d ≤ 1/2*d by linarith [e.pos]) j
    unfold F
    rw [sub_sub_sub_cancel_left,Pi.sub_apply,abs_sub_comm,← Pi.sub_apply,h.subtract a c]
    exact t
  obtain ⟨x,k,e⟩ := fixed (show 0 ≤ 32/25*r by linarith [u.pos]) F i l
  refine ⟨x,k,fun j => ?_⟩
  rw [h.identity k]
  have s : y j-perturb z x j = x j := congrFun e j
  linarith

end ModularTime.Alarm

