import SplitFlatStationCurvature
import SplitLaplaceWaveBase

/-! # Stationarity of the edge normal at the flat vacuum -/
noncomputable section
namespace ADM.Split.Laplace
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat FlatPair Dispersion
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

theorem edge_potential_cancels (n : ℕ) : Cancels n (potentialWith secondEdge) :=
  (edge_stencil n).potential_cancels

theorem SecondStencil.lapse_cancels {L : Second} (h : SecondStencil n L)
    (f : R) (hf : ∀ s : Cell n, sample n f s = sample n f 0) :
    Cancels n (lapse kinetic (potentialWith L) f) :=
  ((kinetic_cancels n).add h.potential_cancels).mul_left
    (fun s => by rw [read_coeff, read_coeff]; exact hf s)

theorem edge_cancels (n : ℕ) : Cancels n (normalEdge 1) :=
  (edge_stencil n).lapse_cancels 1 (fun _ => by simp [sample])

theorem flat_site (f : R) (s : Cell n) :
    (expand n (normalEdge f) s).eval (diagStep n) = 0 := by
  rw [eval_expand]
  change read (diagStep n) s (normalEdge f) = 0
  rw [normalEdge, read_mul, read_add, (kinetic_cancels n).value,
    (edge_potential_cancels n).value, add_zero, mul_zero]

theorem flat_zero (n : ℕ) (f : R) : (grid n (normalEdge f)).eval (diagStep n) = 0 := by
  simp only [grid, Block.eval_scale, Block.eval_collect, flat_site, sum_const_zero, mul_zero]

theorem flat_linear (v : Raw n) :
    (traced v (grid n (normalEdge 1))).eval (diagStep n) = 0 :=
  (edge_cancels n).grid_linear v

theorem SecondStencil.linearization {L : Second} (h : SecondStencil n L)
    (f : R) (v : Raw n) :
    (traced v (grid n (lapse kinetic (potentialWith L) f))).eval (diagStep n) =
      mean n (fun s => sample n f s * curvatureLinear L v s) := by
  have hkin (s : Cell n) : firstVariation v s kinetic = 0 :=
    kinetic_site_linear v s
  simp only [first_grid, lapse, first_mul, first_coeff, zero_mul, zero_add, read_coeff,
    first_add, hkin, h.potential_first, mean_eq, sample]

theorem flat_linearization (f : R) (v : Raw n) :
    (traced v (grid n (normalEdge f))).eval (diagStep n) =
      mean n (fun s => sample n f s * curvatureLinear secondEdge v s) :=
  (edge_stencil n).linearization f v

theorem centered_linearization (f : R) (v : Raw n) :
    (traced v (grid n (normal f))).eval (diagStep n) =
      mean n (fun s => sample n f s * curvatureLinear ddq v s) :=
  (centered_stencil n).linearization f v

/-- Only pure derivatives of transverse diagonal components can change the linear response. -/
theorem flat_linear_change (f : R) (v : Raw n) :
    (traced v (grid n (normalEdge f))).eval (diagStep n) -
      (traced v (grid n (normal f))).eval (diagStep n) =
    mean n (fun s => sample n f s * ∑ i, ∑ k,
      if i = k then 0 else read v s (secondEdge i i k k) - read v s (ddq i i k k)) := by
  rw [flat_linearization, centered_linearization, ← map_sub]
  apply congrArg (mean n)
  funext s
  rw [Pi.sub_apply, ← mul_sub, curvatureLinear, curvatureLinear, ← sum_sub_distrib]
  apply congrArg
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  by_cases h : i = k
  · subst k
    rw [if_pos rfl, sub_self, sub_self, sub_zero]
  rw [if_neg h, edge_mixed h]
  ring

theorem flat_linear_agrees (f : R) (v : Raw n)
    (hv : ∀ s : Cell n, ∀ k, v (s,(k,k),false) = 0) :
    (traced v (grid n (normalEdge f))).eval (diagStep n) =
      (traced v (grid n (normal f))).eval (diagStep n) := by
  apply sub_eq_zero.mp
  rw [flat_linear_change]
  have h (s : Cell n) (i k : I) :
      read v s (secondEdge i i k k) - read v s (ddq i i k k) = 0 := by
    simp [read_pure, q, ddq, symField, read_mul, read_add, read_diff, read_letter, hv]
  simp only [h, ite_self, sum_const_zero, mul_zero, mean_eq]

theorem constant_eval (f : R) (v : Raw n) :
    (FlatPair.degree (diagStep n) 0 (grid n (normalEdge f))).eval v = 0 := by
  rw [degree_zero_eval, flat_zero]

theorem linear_eval (v : Raw n) :
    (FlatPair.degree (diagStep n) 1 (grid n (normalEdge 1))).eval v = 0 := by
  rw [degree_one_eval, Laplace.flat_linear]

variable {A : Type} [Ring A] [Algebra ℂ A]

theorem constant_wick (n : ℕ) (f : R) (F : Family (Addr n Slot) A) :
    (FlatPair.degree (diagStep n) 0 (grid n (normalEdge f))).wick F = 0 := by
  rw [degree_zero_wick, flat_zero, Complex.ofReal_zero, zero_smul]

theorem linear_wick (n : ℕ) (F : Family (Addr n Slot) A) :
    (FlatPair.degree (diagStep n) 1 (grid n (normalEdge 1))).wick F = 0 :=
  degree_one_zero _ _ _ Laplace.flat_linear

#print axioms edge_potential_cancels
#print axioms SecondStencil.lapse_cancels
#print axioms edge_cancels
#print axioms flat_site
#print axioms flat_zero
#print axioms flat_linear
#print axioms SecondStencil.linearization
#print axioms flat_linearization
#print axioms centered_linearization
#print axioms flat_linear_change
#print axioms flat_linear_agrees
#print axioms constant_eval
#print axioms linear_eval
#print axioms constant_wick
#print axioms linear_wick

end ADM.Split.Laplace
