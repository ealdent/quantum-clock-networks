import TorusSpacetimeFrame

/-! # Metric compatibility and the Koszul identity in the signed normal frame -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


namespace Leaf
variable (f : Leaf)

def lower (Y : Symbols) (i j k : Axis) := ∑ l, Y l i j * f.metric l k

theorem lower_time (Y : Symbols) (i j : Axis) : f.lower Y i j none = -Y none i j := by
  simp [lower,Fintype.sum_option,metric]
  ring

theorem lower_space (Y : Symbols) (i j : Axis) (k : I) :
    f.lower Y i j (some k) = ∑ l, Y (some l) i j * f.m.q l k := by
  simp [lower,Fintype.sum_option,metric]

theorem lower_acc (k : I) :
    (∑ l, f.raised l * f.m.q l k) = f.a k := by
  rw [← sum_hit f.m.q f.m.b f.m.reverse f.a k]
  exact sum_congr rfl fun l _ => by rw [f.m.sq l k,mul_comm]; rfl

theorem lower_A (j k : I) :
    (∑ l, f.A l j * f.m.q l k) = f.K j k := congrFun (congrFun f.A_sym j) k

theorem lower_B (j k : I) :
    (∑ l, f.B l j * f.m.q l k) = f.K j k + act f.J f.m.q j k := by
  simp only [B,add_mul,sum_add_distrib,f.lower_A]
  rfl

theorem drag (j k : I) : act f.m.q (transpose f.J) j k = act f.J f.m.q k j :=
  sum_congr rfl fun l _ => by rw [f.m.sq j l,mul_comm]; rfl

theorem lower_torsion (i j k : Axis) :
    f.lower f.gamma i j k - f.lower f.gamma j i k = f.lower f.bracket i j k := by
  simp only [lower,← sum_sub_distrib,← sub_mul,f.torsion]

end Leaf

variable {F : ℝ → Leaf} {Λ : R}

theorem metric_derivative (h : Evolution F Λ) (i j k : Axis) :
    eD (F 0) i (fun t => (F t).metric j k) =
      (F 0).lower (F 0).gamma i j k + (F 0).lower (F 0).gamma i k j := by
  cases i <;> cases j <;> cases k <;>
    simp only [eD,Leaf.metric,Leaf.lower_time,Leaf.lower_space,Leaf.gamma]
  · rw [nD_constant]
    · ring
    · simp [Electric.Chart.dir]
  · rw [nD_zero,Leaf.lower_acc]
    ring
  · rw [nD_zero,Leaf.lower_acc]
    ring
  · rename_i j k
    rw [(h.metric j k).read,Leaf.lower_B,Leaf.lower_B,Leaf.qRate]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Leaf.drag,(F 0).K_sym k j]
    ring
  · simp
  · simp [Leaf.lower_A]
  · simp [Leaf.lower_A]
  · rename_i i j k
    rw [(F 0).m.metric,sum_add_distrib]
    simp only [(F 0).m.sq j]

/-- The connection satisfies the full noncoordinate Koszul formula.
The three bracket terms are essential when lapse or shift vary spatially. -/
theorem koszul (h : Evolution F Λ) (i j k : Axis) :
    let f := F 0
    2 * f.lower f.gamma i j k =
      eD f i (fun t => (F t).metric j k) + eD f j (fun t => (F t).metric k i) -
      eD f k (fun t => (F t).metric i j) +
      f.lower f.bracket i j k - f.lower f.bracket j k i + f.lower f.bracket k i j := by
  dsimp only
  rw [metric_derivative h,metric_derivative h,metric_derivative h,← Leaf.lower_torsion,
    ← Leaf.lower_torsion,← Leaf.lower_torsion]
  ring

#print axioms metric_derivative
#print axioms koszul

end ADM.Quantum.TorusAtlas.Spacetime
