import SplitConformalPotential

/-! # Separated pulses at general lattice backgrounds -/
noncomputable section
namespace ADM.Split.FlatPair.Conformal
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open Cost (Nearby)
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}


theorem block_eval (z : Raw n) (s : Cell n) (e : E) : (expand n e s).eval z = read z s e :=
  eval_expand z e s

private theorem stencil {z w : Raw n} {s : Cell n} {e : E}
    (hl : (expand n e s).On (Cost.localWords s))
    (h : ∀ a : Addr n Slot, Nearby s a.1 → z a = w a) : read z s e = read w s e := by
  rw [← block_eval, ← block_eval, Block.eval, Block.eval]
  apply sum_congr rfl
  intro i hi
  by_cases hz : (expand n e s).c i = 0
  · rw [hz, zero_mul, zero_mul]
  apply congrArg
  unfold mono
  apply congrArg List.prod
  exact List.map_congr_left fun a ha => h a (hl i hi hz a ha)

private theorem remote (z : Raw n) (s x : Cell n) (f : R) (h : ¬ Nearby s x) (a : ℝ) :
    read (z + a • pulse x) s (normal f) = read z s (normal f) := by
  have he (u : Addr n Slot) (hu : Nearby s u.1) : (z + a • pulse x) u = z u := by
    have hp : u.1 ≠ x := fun e => h (e ▸ hu)
    simp [pulse, hp]
  simp only [normal, read_mul, read_coeff, read_add, stencil (Cost.kinetic_local s) he,
    stencil (Cost.potential_local s) he]

private theorem mixed_away (z : Raw n) (s x y : Cell n) (f : R)
    (h : ¬ Nearby s y) (a b : ℝ) :
    mixed s z (normal f) (a • pulse x) (b • pulse y) = 0 := by
  rw [mixed, ← add_assoc, remote _ _ _ _ h, remote _ _ _ _ h]
  ring

private theorem swap (s : Cell n) (z : Raw n) (e : E) (u v : Raw n) :
    mixed s z e u v = mixed s z e v u := by
  rw [mixed, mixed, add_comm u v]
  ring

private theorem centered_pulse {s x : Cell n} (hs : s ≠ x) (a : ℝ) :
    centered s (a • pulse x) := by
  intro c
  simp [pulse, hs]

theorem MetricScale.separated {s : Cell n} {z w : Raw n} {t : ℝ}
    (h : MetricScale s z w t) (f : R) (x y : Cell n) (hxy : ¬ Nearby x y) (a b : ℝ) :
    mixed s z (normal f) (a • pulse x) (b • pulse y) =
      sample n f s * t^6 * mixed s w (normal 1) (a • pulse x) (b • pulse y) := by
  by_cases hs : s = x
  · subst s
    rw [mixed_away _ _ _ _ _ hxy, mixed_away _ _ _ _ _ hxy, mul_zero]
  by_cases ht : s = y
  · subst s
    have h' : ¬ Nearby y x := fun hc => hxy hc.symm
    rw [swap, swap _ w, mixed_away _ _ _ _ _ h', mixed_away _ _ _ _ _ h', mul_zero]
  exact h.smear _ (centered_pulse hs a) (centered_pulse ht b)

theorem double_line (z u v : Raw n) (a b : ℝ) :
    line (line z v b) u a = z + (a • u + b • v) := by
  funext i
  simp only [line, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem flat_mixed (s x y : Cell n) (a b : ℝ) :
    mixed s (diagStep n) (normal 1) (a • pulse x) (b • pulse y) =
      cross s (a • spike x) (b • spike y) := by
  rw [mixed, ← double_line]
  change read (line (line (diagStep n) (pulse y) b) (pulse x) a) s (normal 1) -
    read (line (diagStep n) (pulse x) a) s (normal 1) -
    read (line (diagStep n) (pulse y) b) s (normal 1) + _ = _
  rw [pulse_start, pulse_line, pulse_start, ← perturb_zero]
  rfl

theorem mixed_jump (hn : 20 ≤ n) (s x : Cell n) (f : R) (z : Raw n) (t : ℝ)
    (h : MetricScale s z (diagStep n) t) (a b : ℝ) :
    mixed s z (normal f) (a • pulse x) (b • pulse (jump x)) =
      (3/16:ℝ) / mesh n ^ 2 * a * b * (sample n f s * t^6) *
        (spike (walk x 1) s + spike (walk x 2) s) := by
  rw [h.separated f x _ (jump_separated hn x), flat_mixed,
    cross_pulses s x _ (jump_separated hn x), gradient_cross_jump hn]
  have hm := mesh_pos n
  field_simp
  ring

#print axioms block_eval
#print axioms MetricScale.separated
#print axioms double_line
#print axioms flat_mixed
#print axioms mixed_jump

end ADM.Split.FlatPair.Conformal
