import SplitJetDefectBase
import SplitNodeJet

/-! # Testing every smooth shift kills the symmetric momenta at invertible metrics -/
noncomputable section
namespace ADM.Split.JetDefect
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat Three Three.BetaTest
variable {n : ℕ} {z : Raw n} {X : Vec R} {i a : I}

open NodeJet

theorem spike_read (z : Raw n) (x : Cell n) (a i : I) :
    read z x (SplitADM.shift (spike x a i)) =
      2 * ADM.act (metricAt z (movedSite x)) (momentumAt z x) a i := by
  apply test _ _ _ _ (fun k => spike_value x a i k x)
  intro k j
  simp [spike_derivative]

theorem spike_away (z : Raw n) (x s : Cell n) (a i : I) (h : s ≠ x) :
    read z s (SplitADM.shift (spike x a i)) = 0 := by
  simp only [SplitADM.shift,pairE,read_total,read_mul,read_add,value,spike_value,
    spike_derivative,h,false_and,and_false,↓reduceIte,mul_zero,zero_mul,add_zero,sum_const_zero]

theorem spike_eval (z : Raw n) (x : Cell n) (a i : I) :
    (grid n (SplitADM.shift (spike x a i))).eval z =
      (count n)⁻¹ * (2 * ADM.act (metricAt z (movedSite x)) (momentumAt z x) a i) := by
  rw [read_grid,sum_eq_single x,spike_read]
  · exact fun s _ h => spike_away _ _ _ _ _ h
  simp

def Enforces (z : Raw n) := ∀ X, (grid n (SplitADM.shift X)).eval z = 0

theorem mixed_zero (h : Enforces z) (x : Cell n) :
    ADM.act (metricAt z (movedSite x)) (momentumAt z x) = 0 := by
  funext a i
  have he := h (spike x a i)
  rw [spike_eval] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (inv_ne_zero (count_pos _).ne'))).resolve_left (by norm_num)

theorem momentum_zero (h : Enforces z) (x : Cell n)
    (hg : det (metricAt z (movedSite x)) ≠ 0) : momentumAt z x = 0 :=
  kills _ _ hg (mixed_zero h x)

/-- Exact finite-grid content of the full smooth shift family at an invertible metric. -/
theorem iff_zero (hg : ∀ x, det (metricAt z x) ≠ 0) :
    Enforces z ↔ ∀ x, momentumAt z x = 0 := by
  refine ⟨fun h x => momentum_zero h x (hg _), fun hp X => ?_⟩
  simp only [read_grid,SplitADM.shift,pairE,read_total,read_mul,read_p,hp,Pi.zero_apply,
    zero_mul,sum_const_zero,mul_zero]

#print axioms spike_read
#print axioms spike_away
#print axioms spike_eval
#print axioms mixed_zero
#print axioms momentum_zero
#print axioms iff_zero

end ADM.Split.JetDefect
