import DeSitterFlowDynamics

/-! # Symplectic propagation of arbitrary Cauchy data

The Wronskian argument gives the transfer law for all solutions, without
assuming a representation by positive and negative frequency columns. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter
open ADM.Gowdy.UV (Step)
open Real Filter
open scoped Topology
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 220000

variable {c k : ℝ} (hk : 0 < k)

theorem transfer_coordinates {M N : Step} (hn : N.det = 1) {x p y q : ℝ}
    (h : ∀ A B, y * N.bot A B - q * N.top A B = x * M.bot A B - p * M.top A B) :
    (transfer M N).top x p = y ∧ (transfer M N).bot x p = q := by
  have e : M.adj.top x p = N.adj.top y q := by
    have d := h 0 1
    simp only [Step.top,Step.bot,Step.adj] at d ⊢
    linear_combination -d
  have f : M.adj.bot x p = N.adj.bot y q := by
    have d := h 1 0
    simp only [Step.top,Step.bot,Step.adj] at d ⊢
    linear_combination d
  rw [transfer,comp_top,comp_bot,e,f,← comp_top,← comp_bot,right_inverse hn]
  simp [ident,Step.top,Step.bot]

theorem solution_original (c : ℝ) (A B t : ℝ) :
    (original c k t).top A B = (solution c k hk A B).x t ∧
    (original c k t).bot A B = 2 * (solution c k hk A B).p t / k := by
  rw [original,comp_top,comp_bot,physical_top,physical_bot]
  refine ⟨rfl,?_⟩
  change size c t * sine c k A B t = 2 * (k/2 * (size c t * sine c k A B t)) / k
  field_simp

theorem solution_frame (c : ℝ) (A B d t : ℝ) :
    (frame d c k t).top A B = (solution c k hk A B).y t ∧
    (frame d c k t).bot A B = 2 * (solution c k hk A B).momentum d t / k := by
  have ha := size_pos c t
  rw [frame,comp_top,comp_bot,shear_top,shear_bot]
  change cosine c k A B t - u c k t * sine c k A B t = _ ∧
    sine c k A B t + d * u c k t * (cosine c k A B t - u c k t * sine c k A B t) = _
  simp only [Mode.y,Mode.momentum,solution,u]
  constructor <;> field_simp

include hk

theorem raw_action (f : Mode c k) (s t : ℝ) :
    (raw c k s t).top (f.x s) (2*f.p s/k) = f.x t ∧
    (raw c k s t).bot (f.x s) (2*f.p s/k) = 2*f.p t/k := by
  apply transfer_coordinates (original_det c k t)
  intro A B
  rw [(solution_original hk c A B t).1,(solution_original hk c A B t).2,
      (solution_original hk c A B s).1,(solution_original hk c A B s).2]
  linear_combination (2/k) * f.wronskian (solution c k hk A B) s t

theorem transform_action (f : Mode c k) (d s t : ℝ) :
    (transform d c k s t).top (f.y s) (2*f.momentum d s/k) = f.y t ∧
    (transform d c k s t).bot (f.y s) (2*f.momentum d s/k) = 2*f.momentum d t/k := by
  apply transfer_coordinates (frame_det d c k t)
  intro A B
  rw [(solution_frame hk c A B d t).1,(solution_frame hk c A B d t).2,
      (solution_frame hk c A B d s).1,(solution_frame hk c A B d s).2]
  let g := solution c k hk A B
  have e := ((f.canonical g d t).trans (f.wronskian g s t)).trans (f.canonical g d s).symm
  linear_combination (2/k) * e

theorem unique (f g : Mode c k) (s : ℝ) (hx : f.x s = g.x s) (hp : f.p s = g.p s) :
    f.x = g.x ∧ f.p = g.p := by
  constructor
  · funext t
    rw [← (raw_action hk f s t).1,hx,hp,(raw_action hk g s t).1]
  · funext t
    have e := (raw_action hk f s t).2
    rw [hx,hp,(raw_action hk g s t).2] at e
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) ((div_left_inj' hk.ne').mp e.symm)

/-- Every physical canonical datum at an arbitrary finite reference time. -/
theorem cauchy (c s x p : ℝ) : ∃ f : Mode c k, f.x s = x ∧ f.p s = p := by
  let M := original c k s
  let A := M.adj.top x (2*p/k)
  let B := M.adj.bot x (2*p/k)
  refine ⟨solution c k hk A B,?_⟩
  have a : M.top A B = x := by
    rw [show M.top A B = (comp M M.adj).top x (2*p/k) by rw [comp_top],
      right_inverse (original_det _ _ _)]
    simp [ident,Step.top]
  have b : M.bot A B = 2*p/k := by
    rw [show M.bot A B = (comp M M.adj).bot x (2*p/k) by rw [comp_bot],
      right_inverse (original_det _ _ _)]
    simp [ident,Step.bot]
  rw [← (solution_original hk c A B s).1]
  exact ⟨a,mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    ((div_left_inj' hk.ne').mp ((solution_original hk c A B s).2.symm.trans b))⟩

#print axioms transfer_coordinates
#print axioms raw_action
#print axioms transform_action
#print axioms unique
#print axioms cauchy

end ADM.Quantum.HJ.Flow.DeSitter
