import GowdyVolumeUVDirectBase

/-! # Strong convergence and evolution on the direct integral

The common integrable majorant for the squared fibre errors is four times
the squared input norm. The momentum origin can be ignored throughout.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVDirect
open History (Kin Dynamics)
open Product (Op)
open MeasureTheory Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
variable {U : ι → ℝ → Op E} {V : ℝ → Op E}

theorem direct_tendsto_ae (hu : ∀ i, Regular (U i)) (hv : Regular V)
    (ht : ∀ᵐ k : ℝ ∂volume, ∀ y, Tendsto (fun i => U i k y) l (𝓝 (V k y)))
    (x : Kin E) :
    Tendsto (fun i => direct (U i) (hu i) x) l (𝓝 (direct V hv x)) := by
  have hi : Integrable (fun k => ‖x k‖ ^ 2) (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp x).1).mp (Lp.memLp x)
  refine VolumeProp.dominated (f := fun i k => U i k (x k)) (g := fun k => V k (x k))
    (fun i => direct_ae (hu i) x) (direct_ae hv x) ?_ (hi.const_mul 4) ?_
  · filter_upwards [ht] with k hk
    exact hk (x k)
  · refine Eventually.of_forall fun i => ae_of_all _ fun k => ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans_eq ?_
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    ring

theorem direct_tendsto (hu : ∀ i, Regular (U i)) (hv : Regular V)
    (ht : ∀ k : ℝ, k ≠ 0 → ∀ y, Tendsto (fun i => U i k y) l (𝓝 (V k y)))
    (x : Kin E) :
    Tendsto (fun i => direct (U i) (hu i) x) l (𝓝 (direct V hv x)) := by
  refine direct_tendsto_ae hu hv ?_ x
  have hn : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  exact hn.mono ht

theorem direct_tendsto_apply (hu : ∀ i, Regular (U i)) (hv : Regular V)
    (ht : ∀ k : ℝ, k ≠ 0 → ∀ y, Tendsto (fun i => U i k y) l (𝓝 (V k y)))
    {x : ι → Kin E} {y : Kin E} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => direct (U i) (hu i) (x i)) l (𝓝 (direct V hv y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp hx (ε/2) (half_pos he),
    Metric.tendsto_nhds.mp (direct_tendsto hu hv ht y) (ε/2) (half_pos he)] with i hi hi'
  refine (dist_triangle _ (direct (U i) (hu i) y) _).trans_lt ?_
  rw [(direct (U i) (hu i)).isometry.dist_eq]
  exact add_halves ε ▸ add_lt_add hi hi'

variable [TopologicalSpace ι] [FirstCountableTopology ι]

theorem direct_continuousAt (hu : ∀ i, Regular (U i)) {i : ι}
    (ht : ∀ k : ℝ, k ≠ 0 → ∀ y, ContinuousAt (fun j => U j k y) i)
    (x : Kin E) : ContinuousAt (fun j => direct (U j) (hu j) x) i :=
  direct_tendsto hu (hu i) (fun k hk y => (ht k hk y).tendsto) x

theorem direct_joint (hu : ∀ i, Regular (U i))
    (ht : ∀ k : ℝ, k ≠ 0 → ∀ y, Continuous (fun i => U i k y)) :
    Continuous (fun p : ι × Kin E => direct (U p.1) (hu p.1) p.2) :=
  ArealSum.joint_of_strong
    (fun i => (direct (U i) (hu i)).toLinearIsometry.toContinuousLinearMap)
    (fun x => continuous_iff_continuousAt.mpr fun _ =>
      direct_continuousAt hu (fun k hk y => (ht k hk y).continuousAt) x)
    (fun i x => ((direct (U i) (hu i)).norm_map x).le)

section Evolution

variable (F : ℝ → ℝ → ℝ → Op E)
    (hr : ∀ a b, Regular (fun k => F k a b))
    (hi : ∀ k : ℝ, k ≠ 0 → ∀ a y, F k a a y = y)
    (hc : ∀ k : ℝ, k ≠ 0 → ∀ a b c y, F k b c (F k a b y) = F k a c y)
    (ht : ∀ k : ℝ, k ≠ 0 → ∀ y, Continuous (fun p : ℝ × ℝ => F k p.1 p.2 y))

/-- Assemble the fibre propagators. The origin need not satisfy any time law. -/
def dynamics : Dynamics (Kin E) where
  U a b := direct (fun k => F k a b) (hr a b)
  self a := direct_id (hr a a) (fun k hk => hi k hk a)
  comp a b c := direct_comp (hr a b) (hr b c) (hr a c) (fun k hk => hc k hk a b c)
  joint := by
    have hj := direct_joint (U := fun p : ℝ × ℝ => fun k => F k p.1 p.2)
      (fun p => hr p.1 p.2) ht
    exact hj.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)

theorem dynamics_ae (a b : ℝ) (x : Kin E) :
    ∀ᵐ k : ℝ ∂volume, (dynamics F hr hi hc ht).U a b x k = F k a b (x k) :=
  direct_ae (hr a b) x

end Evolution

#print axioms direct_tendsto_ae
#print axioms direct_tendsto
#print axioms direct_tendsto_apply
#print axioms direct_continuousAt
#print axioms direct_joint
#print axioms dynamics
#print axioms dynamics_ae
end ADM.Gowdy.VolumeUVDirect
