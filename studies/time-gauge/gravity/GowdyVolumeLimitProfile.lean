import GowdyVolumeLimitCompact

/-! # The clock bounds survive the same extraction at all readings -/
noncomputable section
namespace ADM.Gowdy.VolumeLimit
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory VolumeSharp VolumePack VolumeFlow
open ArealFourier (fourier)
open scoped ENNReal
variable {D a b c d h ε : ℝ} {f g : Plane → ℝ} {F : ℕ → Plane → ℝ}

theorem local_control (hf : ∀ n, Profile D (F n)) : Control F := by
  intro p ε hε
  have hm := (modulus_cont D p).tendsto p
  rw [modulus_self] at hm
  filter_upwards [hm.eventually_lt_const hε] with q hq n
  rw [Real.dist_eq]
  exact ((hf n).control p q).trans_lt hq

theorem continuous (hf : Profile D f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [local_control (F := fun _ => f) (fun _ => hf) p ε hε] with q hq
  rw [dist_comm]
  exact hq 0

theorem closed (hf : ∀ n, Profile D (F n))
    (ht : ∀ p, Tendsto (fun n => F n p) atTop (𝓝 (g p))) : Profile D g := by
  constructor
  · exact fun p => isClosed_Icc.mem_of_tendsto (ht p) (Eventually.of_forall fun n => (hf n).prob p)
  · intro c
    exact tendsto_nhds_unique (ht (0,c)) (tendsto_const_nhds.congr
      (fun n => ((hf n).initial c).symm))
  · intro a b c d hab h
    exact le_of_tendsto_of_tendsto (ht (b,d)) (ht (a,c))
      (Eventually.of_forall fun n => (hf n).cone hab h)
  · exact fun p q => le_of_tendsto ((ht p).sub (ht q)).abs
      (Eventually.of_forall fun n => (hf n).control p q)
  · intro h w hh hw L
    exact le_of_tendsto ((ht (-h,-(L+w))).add (tendsto_const_nhds.sub (ht (h,L+w))))
      (Eventually.of_forall fun n => (hf n).travel hh hw L)

theorem joint (hf : ∀ n, Profile D (F n)) :
    ∃ (φ : ℕ → ℕ) (g : Plane → ℝ), StrictMono φ ∧ Profile D g ∧
      (∀ p, Tendsto (fun n => F (φ n) p) atTop (𝓝 (g p))) ∧
      TendstoLocallyUniformly (F ∘ φ) g atTop := by
  obtain ⟨φ,g,hφ,ht,hu⟩ := compact isCompact_Icc (fun n p => (hf n).prob p) (local_control hf)
  exact ⟨φ,g,hφ,closed (F := F ∘ φ) (fun n => hf (φ n)) ht,ht,hu⟩

#print axioms local_control
#print axioms continuous
#print axioms closed
#print axioms joint

end ADM.Gowdy.VolumeLimit
