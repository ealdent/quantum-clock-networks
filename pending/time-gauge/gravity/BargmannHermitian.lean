import Bargmann

/-! # Hermiticity and regularity of all normalized matrix elements -/
noncomputable section
namespace ADM.Quantum.Bargmann
open Filter Set
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem flip_labels (μ ν : Multiset ι) :
    ((labels ν μ).map flip).Perm (labels μ ν) := by
  simpa only [labels,List.map_append,List.map_map,Function.comp_def,flip,Bool.not_false,
    Bool.not_true] using
    (List.perm_append_comm (l₁ := ν.toList.map (fun i => (i,false)))
      (l₂ := μ.toList.map (fun i => (i,true))))

variable {s : ℝ} {f : Phase ι → ℂ}

theorem hermitian (hf : ContDiffAt ℝ ∞ f (origin s))
    (hr : (fun y => conj (f y)) =ᶠ[𝓝 (origin s)] f) (μ ν : Multiset ι) :
    entry f s μ ν = conj (entry f s ν μ) := by
  rw [entry,entry,map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,
    jet_real _ hf hr,jet_perm (flip_labels μ ν) hf,mul_comm (weight ν:ℂ)]

theorem entry_smooth (hf : ContDiffAt ℝ ∞ f (origin s)) (μ ν : Multiset ι) :
    ContDiffAt ℝ ∞ (fun r => entry f r μ ν) s := by
  have hg : ContDiffAt ℝ ∞ (origin (ι:=ι)) s :=
    contDiffAt_id.prodMk contDiffAt_const
  exact ((jet_smooth (labels μ ν) hf).comp s hg).div_const _

#print axioms flip_labels
#print axioms hermitian
#print axioms entry_smooth

end ADM.Quantum.Bargmann
