import SplitSqueezeBounds

/-! # Degrees two through ten of the squeezed uniform normal on the vacuum -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat FlatPair
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

/-- Combine the kinetic and potential contributions within the same homogeneous degree. -/
def band (n : ℕ) (r : ℝ) (k : ℕ) (x : Cell n) : Chart n Slot :=
  (((FlatPair.degree (diagStep n) k (expand n kinetic x)).scale (r^2)).plus
    (FlatPair.degree (diagStep n) k (expand n potential x))).scale (count n)⁻¹

theorem band_length (r : ℝ) (k : ℕ) (x : Cell n) :
    (band n r k x).On (fun l => l.length = k) :=
  Block.On.scale _ ((Block.On.scale _ (degree_length _ _ _)).plus (degree_length _ _ _))

private theorem value_degrees (d : ℝ) (e : E)
    (hl : ∀ x : Cell n, (expand n e x).On (fun l => l.length ≤ 10))
    (hz : ∑ x : Cell n, (expand n e x).eval (diagStep n) = 0)
    (hv : ∀ v : Raw n, ∑ x : Cell n, (traced v (expand n e x)).eval (diagStep n) = 0) :
    value n d e = (((count n)⁻¹ : ℝ) : ℂ) • ∑ k ∈ Ico 2 11,
      (d : ℂ)^k • ∑ x, (FlatPair.degree (diagStep n) k (expand n e x)).wick (Fock n) 1 := by
  rw [value,grid,Block.wick_scale,Block.wick_collect,
    sum_displaced_tail _ _ _ hl hz hv,LinearMap.smul_apply]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply]

theorem state_degrees (n : ℕ) (d r : ℝ) :
    state n d r = ∑ k ∈ Ico 2 11,
      (d : ℂ)^k • ∑ x, (band n r k x).wick (Fock n) 1 := by
  have hp (x : Cell n) : (expand n potential x).On (fun l => l.length ≤ 10) :=
    (on_degree (Cost.potential_degree x)).mono fun _ h => h.trans (by decide)
  rw [split,value_degrees d kinetic (fun x => on_degree (Cost.kinetic_degree x))
    (kinetic_zero n) kinetic_linear,value_degrees d potential hp (potential_zero n) potential_linear]
  simp only [Finset.smul_sum,←sum_add_distrib]
  exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => by
    simp only [band,Block.wick_scale,Block.wick_plus,LinearMap.smul_apply,
      LinearMap.add_apply,Complex.ofReal_pow]
    module

#print axioms band
#print axioms band_length
#print axioms state_degrees
end ADM.Split.Squeeze
