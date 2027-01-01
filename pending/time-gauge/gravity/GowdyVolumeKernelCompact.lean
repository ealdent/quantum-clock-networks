import GowdyVolumeKernelCrop

/-! # One extraction for every signed momentum offset and log area -/
noncomputable section
namespace ADM.Gowdy.VolumeKernel
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory VolumeProp VolumeGraph VolumeSharp VolumeGram
open scoped InnerProductSpace ComplexConjugate
variable {D h a b s p q : ℝ}

open VolumeLimit
variable {s : ℕ → ℝ} {G : ℕ → Kernel} {g : Kernel}

def Converges (G : ℕ → Kernel) (g : Kernel) : Prop :=
  TendstoLocallyUniformly (fun n => flat (G n)) (flat g) atTop

theorem Converges.point (hg : Converges G g) (t p q : ℝ) :
    Tendsto (fun n => G n t p q) atTop (𝓝 (g t p q)) :=
  by
    unfold Converges at hg
    have hm := tendstoLocallyUniformlyOn_univ.mpr hg
    have hn := hm.tendsto_at (mem_univ (t,p,q))
    exact hn

theorem unclip (hs : Tendsto s atTop atTop)
    (hc : TendstoLocallyUniformly (fun n x => flat (G n) (crop (s n) x))
      (flat g) atTop) : Converges G g := by
  refine Metric.tendstoLocallyUniformly_iff.mpr ?_
  intro ε hε x
  obtain ⟨U,hU,hu⟩ := crop_right hs x
  obtain ⟨V,hV,hv⟩ := Metric.tendstoLocallyUniformly_iff.mp hc ε hε x
  refine ⟨U ∩ V,inter_mem hU hV,?_⟩
  filter_upwards [hu,hv] with n hn hm y hy
  simpa only [hn y hy.1] using hm y hy.2

theorem extraction (hs : Tendsto s atTop atTop)
    (hb : ∀ n x, ‖flat (G n) x‖ ≤ 1)
    (hm : ∀ n x y, ‖flat (G n) (crop (s n) x) - flat (G n) (crop (s n) y)‖ ≤
      variation D x y) :
    ∃ (φ : ℕ → ℕ) (g : Kernel), StrictMono φ ∧ Converges (G ∘ φ) g ∧
      ∀ x y, ‖flat g x - flat g y‖ ≤ variation D x y := by
  let F (n : ℕ) (x : Domain) := flat (G n) (crop (s n) x)
  have hc : Control F := by
    intro x ε hε
    have h : variation D x x < ε := by rwa [variation_self]
    filter_upwards [(variation_cont D x).continuousAt.eventually (gt_mem_nhds h)] with y hy n
    rw [dist_eq_norm]
    exact (hm n x y).trans_lt hy
  have hk : ∀ n x, F n x ∈ Metric.closedBall (0:ℂ) 1 := by
    intro n x
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hb n _
  obtain ⟨φ,z,hφ,ht,hu⟩ := VolumeLimit.compact (isCompact_closedBall (0:ℂ) 1) hk hc
  refine ⟨φ,fun t p q => z (t,p,q),hφ,unclip (hs.comp hφ.tendsto_atTop) hu,?_⟩
  intro x y
  exact le_of_tendsto ((ht x).sub (ht y)).norm
    (Eventually.of_forall fun n => hm (φ n) x y)

#print axioms Converges
#print axioms Converges.point
#print axioms unclip
#print axioms extraction

end ADM.Gowdy.VolumeKernel
