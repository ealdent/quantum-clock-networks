import SplitRepeatKinetic

/-! # Derivative factors remove the leading trace response of curvature -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM
variable {n : ℕ} (x : Raw n) (s : Cell n)

theorem top_cofactor (i j : I) : ∃ a, Top x s (cofE i j) 2 a := by
  fin_cases i <;> fin_cases j <;>
    exact ⟨_, ((top_q x s _ _).mul (top_q x s _ _)).sub
      ((top_q x s _ _).mul (top_q x s _ _))⟩

theorem top_dq (r : Radius) (i j k : I) : Top x s (dq r i j k) 1 0 := by
  have h (u v : I) : Top x s (.step (.diff i r) (.field ((u,v),false))) 1 0 :=
    Top.diff r i (fun y => top_field x y u v)
  have hh := ((h j k).add (h k j)).halfMul
  rw [add_zero,mul_zero] at hh
  exact hh

theorem top_ddq (i j k l : I) : Top x s (ddq i j k l) 1 0 := by
  have h (u v : I) : Top x s (.step (.diff i r1)
      (.step (.diff j r1) (.field ((u,v),false)))) 1 0 :=
    Top.diff r1 i (fun _ => Top.diff r1 j (fun y => top_field x y u v))
  have hh := ((h k l).add (h l k)).halfMul
  rw [add_zero,mul_zero] at hh
  exact hh

theorem top_first (r : Radius) (l i j : I) : Top x s (firstE r l i j) 1 0 := by
  have h := (((top_dq x s r i l j).add (top_dq x s r j l i)).sub (top_dq x s r l i j)).halfMul
  rw [add_zero,sub_zero,mul_zero] at h
  exact h

theorem top_firstD (a l i j : I) : Top x s (firstDE a l i j) 1 0 := by
  have h := (((top_ddq x s a i l j).add (top_ddq x s a j l i)).sub (top_ddq x s a l i j)).halfMul
  rw [add_zero,sub_zero,mul_zero] at h
  exact h

namespace Top
variable {x : Raw n} {s : Cell n} {e f : E} {d p : ℕ} {a : ℝ}
theorem prod0 (h : Top x s e d a) (k : Top x s f p 0) : Top x s (.mul e f) (d+p) 0 := by
  simpa only [mul_zero] using h.mul k
theorem add0 (h : Top x s e d 0) (k : Top x s f d 0) : Top x s (.add e f) d 0 := by
  simpa only [add_zero] using h.add k
theorem sub0 (h : Top x s e d 0) (k : Top x s f d 0) : Top x s (.sub e f) d 0 := by
  simpa only [sub_zero] using h.sub k
theorem sum0 {α : Type} [Fintype α] {e : α → E} (h : ∀ i, Top x s (e i) d 0) :
    Top x s (.total e) d 0 := by
  simpa only [Finset.sum_const_zero] using Top.total h
end Top

theorem top_gamma (r : Radius) (k i j : I) : Top x s (gammaE r k i j) 3 0 :=
  Top.sum0 fun l => (top_cofactor x s k l).choose_spec.prod0 (top_first x s r l i j)

theorem top_gammaD (a k i j : I) : Top x s (gammaDE a k i j) 6 0 :=
  Top.sum0 fun l => (top_cofactor x s k l).choose_spec.prod0
    (((top_delta x s).prod0 (top_firstD x s a l i j)).sub0 (Top.sum0 fun u =>
      (top_dq x s r1 a l u).prod0 (top_gamma x s r2 u i j)))

theorem top_ricci (i j : I) : Top x s (ricciE i j) 6 0 := by
  have tr (k : I) := Top.sum0 fun l => top_gamma x s r1 l k l
  exact Top.sum0 fun k =>
    (((top_gammaD x s k k i j).add0 ((tr k).prod0 (top_gamma x s r2 k i j))).sub0
      (Top.sum0 fun l => (top_gamma x s r1 k i l).prod0 (top_gamma x s r2 l k j))).sub0
      (top_gammaD x s i k j k)

theorem top_potential : Top x s potential 8 0 := by
  have z : Top x s (.coeff 0) 8 0 := by
    change Lead (fun _ => TorusSpace.eval (node n s) 0) 8 0
    simp only [map_zero]
    exact (Lead.const 0).higher (by decide)
  exact z.sub0 (Top.sum0 fun i => Top.sum0 fun j =>
    (top_cofactor x s i j).choose_spec.prod0 (top_ricci x s i j))

#print axioms top_cofactor
#print axioms top_dq
#print axioms top_ddq
#print axioms top_first
#print axioms top_firstD
#print axioms Top.prod0
#print axioms Top.add0
#print axioms Top.sub0
#print axioms Top.sum0
#print axioms top_gamma
#print axioms top_gammaD
#print axioms top_ricci
#print axioms top_potential

end ADM.Split.Repeat
