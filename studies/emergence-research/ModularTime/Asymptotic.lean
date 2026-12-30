import ModularTime.FiniteLimit

/-! Limits of the actual suprema over finite devices. A stationary
source and a free sender agree up to a vanishing additive error. -/
namespace ModularTime.Lattice
open Real Finset PathClock PathMoments Matrix DateBit SignalInfo SignalRead MeasureTheory
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {n d : ℕ} {L : ℝ}
open Filter Topology

def scores (requireQuiet : Prop) (L : ℝ) : Set ℝ :=
  {x | ∃ (d : ℕ) (_ : NeZero d) (C : Clock d) (R : Orbit C)
         (μ : Measure Interval) (_ : IsProbabilityMeasure μ),
    (requireQuiet → C.quiet (R.avg μ)) ∧ R.path.budget L ∧ R.path.information μ = x}

def capacity (requireQuiet : Prop) (L : ℝ) := sSup (scores requireQuiet L)
def sender := capacity False
def partner := capacity True

theorem above (A : Prop) (lo : 0 < L) : ∃ x ∈ scores A L, lead L < x := by
  obtain ⟨d,p,C,μ,q,z,m,e⟩ := finite lo
  refine ⟨_,⟨d,p,C,Orbit.pure C,μ,q,?_,?_,?_⟩,e⟩
  · intro _
    rwa [Orbit.avg,Physical.pure_path]
  · rwa [Physical.pure_path]
  rw [Physical.pure_path]

theorem bounded (A : Prop) (lo : 0 < L) :
    ∀ x ∈ scores A L, x ≤ lead L + correction L := by
  rintro _ ⟨d,p,C,R,μ,q,_,b,rfl⟩
  exact (sandwich lo).2 d C R μ b

theorem limits (A : Prop) (lo : 0 < L) :
    lead L < capacity A L ∧ capacity A L ≤ lead L + correction L := by
  obtain ⟨x,m,h⟩ := above A lo
  exact ⟨h.trans_le (le_csSup ⟨_,bounded A lo⟩ m),csSup_le ⟨x,m⟩ (bounded A lo)⟩

theorem gap (lo : 0 < L) : 0 ≤ sender L - partner L ∧ sender L - partner L < correction L := by
  have p : partner L ≤ sender L := by
    obtain ⟨x,m,_⟩ := above True lo
    apply csSup_le ⟨x,m⟩
    rintro y ⟨d,p,C,R,μ,q,_,b,e⟩
    exact le_csSup ⟨_,bounded False lo⟩ ⟨d,p,C,R,μ,q,False.elim,b,e⟩
  refine ⟨sub_nonneg.mpr p,?_⟩
  unfold partner sender
  linarith only [(limits True lo).1,(limits False lo).2]

theorem tail : Tendsto correction atTop (𝓝 0) := by
  have m : Tendsto (fun x : ℝ => √(2*π)/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa only [add_zero,Real.log_one] using (m.const_add 1).log (by norm_num)

theorem advantage : Tendsto (fun L => sender L - partner L) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tail ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x h using (gap h).1
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x h using (gap h).2.le

theorem asymptotic (A : Prop) :
    Tendsto (fun L => capacity A L - lead L) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tail ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x h using sub_nonneg.mpr (limits A h).1.le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x h
  exact sub_le_iff_le_add'.mpr (limits A h).2

theorem short (lo : 0 < L) (hi : L ≤ π/2) : partner L = Clock.ceiling L := by
  have m : Clock.ceiling L ∈ scores True L := by
    obtain ⟨q,b,a,_⟩ := Physical.optimum lo.le hi
    exact ⟨2,inferInstance,_,_,balanced,inferInstance,fun _ => q,b,a⟩
  apply le_antisymm _ (le_csSup ⟨_,bounded True lo⟩ m)
  apply csSup_le ⟨_,m⟩
  rintro _ ⟨d,p,C,R,μ,q,h,b,rfl⟩
  exact (Physical.stationary R μ (h trivial) b hi).1

end
end ModularTime.Lattice
