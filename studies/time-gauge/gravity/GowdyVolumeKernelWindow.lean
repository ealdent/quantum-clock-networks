import GowdyVolumeKernelRotor

/-! # Limit densities on unbounded volume strips -/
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

open VolumeLimit VolumeGramLaw
variable {F : ℕ → Plane → ℝ} {f : Plane → ℝ} {G : ℕ → Kernel} {g : Kernel}

def Window (f : Plane → ℝ) (g : Kernel) : Prop :=
  ∀ t : ℝ, ∀ l r : ℝ, l ≤ r → f (t,r) - f (t,l) =
    ∫ c in Ioc l r, density (g t) t c

theorem Admissible.regular (hg : Admissible D g) (t : ℝ) : VolumeGramLaw.Regular (g t) :=
  (hg.normalized t).continuous.continuousOn

theorem Converges.onSquare (hg : Converges G g) (t : ℝ) :
    TendstoUniformlyOn (fun n (z : ℝ × ℝ) => G n t z.1 z.2)
      (fun z => g t z.1 z.2) atTop VolumeGramLaw.square := by
  unfold Converges at hg
  have hc := hg.comp (fun z : ℝ × ℝ => (t,z)) (continuous_const.prodMk continuous_id)
  exact tendstoLocallyUniformly_iff_forall_isCompact.mp hc _
    (isCompact_Icc.prod isCompact_Icc)

theorem Joint.window (hj : Joint D F G f g) (hr : ∀ n t, VolumeGramLaw.Regular (G n t))
    (he : ∀ n, Window (F n) (G n)) : Window f g := by
  intro t l r hlr
  have ht := window_tendsto (fun n => hr n t) (hj.data.regular t)
    (hj.overlap.onSquare t) t hlr
  have hu := (hj.law.pointwise (t,r)).sub (hj.law.pointwise (t,l))
  exact tendsto_nhds_unique (hu.congr (fun n => he n t l r hlr)) ht

theorem Joint.density_strip (hj : Joint D F G f g) (hr : ∀ n t, VolumeGramLaw.Regular (G n t))
    (h : ℝ) :
    TendstoUniformlyOn (fun n (x : Plane) => density (G n x.1) x.1 x.2)
      (fun x => density (g x.1) x.1 x.2) atTop {x | |x.1| ≤ h} := by
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp hj.overlap
    (Icc (-h) h ×ˢ VolumeGramLaw.square) (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε*Real.pi)
    (by positivity)] with n hn x hx
  rw [Real.dist_eq]
  have ht : x.1 ∈ Icc (-h) h := abs_le.mp hx
  refine lt_of_le_of_lt (density_bound (hj.data.regular x.1) (hr n x.1)
    (ε := ε*Real.pi) ?_ _ _) ?_
  · intro p hp q hq
    have hm := hn (x.1,p,q) ⟨ht,hp,hq⟩
    rw [dist_eq_norm] at hm
    exact hm.le
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hε Real.pi_pos]

#print axioms Window
#print axioms Admissible.regular
#print axioms Converges.onSquare
#print axioms Joint.window
#print axioms Joint.density_strip

end ADM.Gowdy.VolumeKernel
