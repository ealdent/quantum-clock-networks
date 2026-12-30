import LatticeExactWindow
import LatticeExactExtension

/-! # Exact pointwise equations on a neighbourhood of zero amplitude -/
noncomputable section
namespace ADM.Quantum.LatticeExact
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 500000
open LatticeLift
open LatticeCharge (Site Data charge)
open scoped ContDiff

theorem from_periodic {h k : Tensor R} {F : ℝ → R} {c δ : ℝ} {Z : Mat}
    (hh : Transverse h) (hk : Transverse k) (hc : c ≠ 0) (hd : 0 < δ)
    (hs : ∀ s, Sym (Z s)) (hz : system h k c F δ Z = 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), residual h c t (t • k) = t^2 • F t) :
    ∀ᶠ t in 𝓝 (0:ℝ), residual h c t (lifted δ k Z t) = 0 ∧
      flux (g (path h t)).q (lifted δ k Z t) = 0 := by
  have h₁ (s : ℝ) : scalarEq h k c F (amp δ s) (Z s) = 0 :=
    congrFun (congrArg Prod.fst hz) s
  have h₂ (s : ℝ) (j : I) : shiftEq h k (amp δ s) (Z s) j = 0 :=
    congrFun (congrFun (congrArg Prod.snd hz) j) s
  filter_upwards [he,path_q hh.sym,amp_right hd] with t ht hq ha
  let s := Real.arcsin (t/δ)
  constructor
  · exact scalar_recover h k hc F t ht (Z s) (by rw [← ha]; exact h₁ s)
  · funext j
    rw [hq]
    exact shift_recover hk t (hs s) j (by rw [← ha]; exact h₂ s j)

/-- A single bounded joint Fourier correction gives exact constraints for all
small amplitudes. The launched metric remains exactly δ + t h on that interval. -/
theorem converged {S : Finset Site} {x p : Data} {c : ℝ} (hc : c ≠ 0) (hz : charge S x p = 0) :
    ∃ (δ r : ℝ) (Z : Mat), 0 < δ ∧ Safe (metricField S x) Z r ∧
      ∀ᶠ t in 𝓝 (0:ℝ),
        residual (metricField S x) c t (lifted δ (metricField S p) Z t) = 0 ∧
        flux (g (path (metricField S x) t)).q (lifted δ (metricField S p) Z t) = 0 := by
  have hh := metric_tt S x
  have hk := metric_tt S p
  obtain ⟨F,hf,he⟩ := residual_start hh hk c
  obtain ⟨M,_,hw⟩ := periodic_solution hc hz hf
  obtain ⟨δ,hd,Z,hs,heq⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (hw.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨δ,2*M,Z,hd,hs,from_periodic hh hk hc hd (fun s => (hs.gauge s).1) heq he⟩

theorem path_scalar_zero {h : Tensor R} (hh : Sym h) (t : ℝ) : phi (path h t) = 0 := by
  rw [path,Region.move]
  split
  · simp only [project_pack (h,0) hh]
    change (0 : R) + t • (0 : R) = 0
    rw [smul_zero,add_zero]
  · rfl

#print axioms converged
#print axioms path_scalar_zero
end ADM.Quantum.LatticeExact
