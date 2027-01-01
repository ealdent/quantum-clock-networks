import TorusQuantumBase

/-! # Exact restriction to the wave-only quantum matrix -/
noncomputable section
namespace ADM.Quantum.TorusQuantum
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 990000

theorem normSq_raise {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ↪ κ) (z : Phase ι) :
    ∑ j, Complex.normSq ((raise e z).2 j) = ∑ i, Complex.normSq (z.2 i) := by
  classical
  let A := Finset.univ.image e
  have hA : ∑ j ∈ A, Complex.normSq ((raise e z).2 j) =
      ∑ j, Complex.normSq ((raise e z).2 j) := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ hj
    have hout : j ∉ range e := by
      rintro ⟨i,rfl⟩
      exact hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [raise_outside e z hout,Complex.normSq_zero]
  rw [← hA]
  unfold A
  rw [Finset.sum_image e.injective.injOn]
  simp only [raise_image]

variable {S T : Finset Site} {s t c r : ℝ} (b : ScaleTT.Frame) (ρ : Width)

def waveIn (S : Finset Site) : ScaleTT.Mode S ↪ Mode S := ⟨Sum.inr,Sum.inr_injective⟩

@[simp] theorem wavePhase_raise (z : Phase (ScaleTT.Mode S)) :
    wavePhase S (raise (waveIn S) z) = z :=
  Prod.ext rfl (funext fun i => raise_image (waveIn S) z i)

@[simp] theorem raise_hom_zero (z : Phase (ScaleTT.Mode S)) (i : Fin 5) :
    (raise (waveIn S) z).2 (.inl i) = 0 :=
  raise_outside _ _ (by rintro ⟨j,hj⟩; cases hj)

theorem decode_wave (z : Phase (ScaleTT.Mode S)) :
    decode b ρ S (raise (waveIn S) z) = TorusModuli.embed (b.decode S z) := by
  rw [decode_apply,wavePhase_raise,TorusModuli.embed_apply]
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl))
  · funext i
    simp [shearQ]
  · funext i
    simp [shearP]

theorem radial_wave (z : Phase (ScaleTT.Mode S)) :
    radial (raise (waveIn S) z) = ScaleTT.radial z := normSq_raise _ z

variable (u : TorusModuli.Chart S s c) (v : LatticeChart.Chart S t c)

theorem kernel_wave (hu : Inside s u.t ((r,0,0) : Input S))
    (hv : LatticeChart.Inside t v.t ((r,0,0) : LatticeChart.Input S)) :
    kernel b ρ u ∘ raise (waveIn S) =ᶠ[𝓝 (origin r)] ScaleTT.kernel b v := by
  have hg := u.H_germ_at v (d := ((r,0,0) : LatticeChart.Input S)) hu hv
  have hd : Tendsto (b.decode S) (𝓝 (origin r)) (𝓝 ((r,0,0) : LatticeChart.Input S)) := by
    simpa using (b.decode S).continuous.tendsto (origin r)
  filter_upwards [hd.eventually hg] with z hz
  rw [Function.comp_apply,kernel,ScaleTT.kernel,radial_wave,decode_wave]
  exact congrArg (fun a : ℝ => Complex.ofReal (Real.exp (ScaleTT.radial z) * a)) hz

/-- Both the outgoing and incoming occupations have zero homogeneous
multiplicity. The two nonlinear chart witnesses may have different centers. -/
theorem matrix_wave (hu : Inside s u.t ((r,0,0) : Input S))
    (hv : LatticeChart.Inside t v.t ((r,0,0) : LatticeChart.Input S))
    (μ ν : ScaleTT.Occ S) :
    matrix b ρ u r (μ.map Sum.inr) (ν.map Sum.inr) = ScaleTT.matrix b v r μ ν :=
  entry_raise_germ (waveIn S) μ ν (kernel_origin_smooth b ρ u hu) (kernel_wave b ρ u v hu hv)

theorem matrix_zero (hu : Inside s u.t ((r,0,0) : Input S)) : matrix b ρ u r 0 0 = 0 := by
  let w := Classical.choice (LatticeChart.chart_exists S r u.branch)
  have hw := w.near.self_of_nhds
  simpa only [Multiset.map_zero,ScaleTT.matrix_zero b w hw] using matrix_wave b ρ u w hu hw 0 0

#print axioms normSq_raise
#print axioms decode_wave
#print axioms kernel_wave
#print axioms matrix_wave
#print axioms matrix_zero

end ADM.Quantum.TorusQuantum
