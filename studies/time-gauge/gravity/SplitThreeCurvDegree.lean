import SplitThreeBase
import SplitRepeatCurvature

/-! # One degree below the nominal top order of the curvature stencil -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000


variable {n : ℕ}

private theorem drop_degree {d : ℕ} {f : ℝ → ℝ} (h : Lead f (d+1) 0) :
    ∃ a, Lead f d a := by
  obtain ⟨p,hp,hd,hc⟩ := h
  refine ⟨p.coeff d,p,hp,Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_,rfl⟩
  intro k hk
  rcases (Nat.succ_le_of_lt hk).eq_or_lt with he|he
  · rwa [←he]
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt he)

private theorem drop_first {x : Raw n} {s : Cell n} {e : E} (h : Top x s e 1 0) :
    Top x s e 0 (read x s e) := by
  obtain ⟨a,ha⟩ := drop_degree (d:=0) h
  have he := ha.unique_zero 0
  have hz : line x (diagStep n) 0 = x := by funext k; simp [line]
  rw [hz] at he
  rw [he]
  exact ha

variable (x : Raw n) (s : Cell n)

theorem trace_cof (i j : I) : Top x s (cofE i j) 2 (delta i j) := by
  have h (a b c d e f g h : I) := ((top_q x s a b).mul (top_q x s c d)).sub
    ((top_q x s e f).mul (top_q x s g h))
  fin_cases i <;> fin_cases j
  · simpa [cofE,delta] using h 1 1 2 2 1 2 2 1
  · simpa [cofE,delta] using h 1 2 2 0 1 0 2 2
  · simpa [cofE,delta] using h 1 0 2 1 1 1 2 0
  · simpa [cofE,delta] using h 0 2 2 1 0 1 2 2
  · simpa [cofE,delta] using h 0 0 2 2 0 2 2 0
  · simpa [cofE,delta] using h 0 1 2 0 0 0 2 1
  · simpa [cofE,delta] using h 0 1 1 2 0 2 1 1
  · simpa [cofE,delta] using h 0 2 1 0 0 0 1 2
  · simpa [cofE,delta] using h 0 0 1 1 0 1 1 0

theorem trace_gamma (r : Radius) (k i j : I) :
    ∃ a, Top x s (gammaE r k i j) 2 a :=
  drop_degree (d:=2) (top_gamma x s r k i j)

private theorem lower_term (a l i j : I) :
    Top x s (.total fun u => .mul (dq r1 a l u) (gammaE r2 u i j)) 3 0 := by
  refine Top.sum0 fun u => ?_
  obtain ⟨b,hb⟩ := trace_gamma x s r2 u i j
  exact Lead.higher ((drop_first (top_dq x s r1 a l u)).mul hb) (by decide : 0+2 < 3)

theorem trace_gammaD (a k i j : I) :
    Top x s (gammaDE a k i j) 5 (read x s (firstDE a k i j)) := by
  have h := Top.total (fun l => (trace_cof x s k l).mul
    (((top_delta x s).mul (drop_first (top_firstD x s a l i j))).sub
      (lower_term x s a l i j)))
  simpa [gammaDE,delta] using h

#print axioms trace_cof
#print axioms trace_gamma
#print axioms trace_gammaD
end ADM.Split.Three
