import BargmannCharge
import BargmannInclusion

/-! # Finite Bargmann derivatives, symmetry and cutoff stability -/
noncomputable section
namespace ADM.Quantum.Bargmann
open Filter Set
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 120000

variable {ι : Type}

variable {κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

theorem twist_raise (e : ι ↪ κ) (a : κ → ℂ) (x : Phase ι) :
    twist a (raise e x) = raise e (twist (a ∘ e) x) := by
  refine Prod.ext rfl ?_
  funext j
  change a j * (raise e x).2 j = _
  by_cases h : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    rw [raise_image,raise_image]
    rfl
  · rw [raise_outside e _ h,raise_outside e _ h,mul_zero]

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

/-- Two different cutoffs and enumerations give the same matrix element whenever
both symbols are restrictions of a common germ and the occupations agree there. -/
theorem entry_common_cutoff (e : ι ↪ τ) (d : κ ↪ τ)
    {s : ℝ} {F : Phase τ → ℂ} {f : Phase ι → ℂ} {g : Phase κ → ℂ}
    {μ ν : Multiset ι} {α β : Multiset κ}
    (hF : ContDiffAt ℝ ∞ F (origin s))
    (hf : F ∘ raise e =ᶠ[𝓝 (origin s)] f) (hg : F ∘ raise d =ᶠ[𝓝 (origin s)] g)
    (hμ : μ.map e = α.map d) (hν : ν.map e = β.map d) :
    entry f s μ ν = entry g s α β := by
  rw [← entry_raise_germ e μ ν hF hf,← entry_raise_germ d α β hF hg,hμ,hν]

#print axioms jet_smooth
#print axioms jet_perm
#print axioms jet_conj
#print axioms selection
#print axioms charge_selection
#print axioms twist_raise
#print axioms entry_raise
#print axioms entry_common_cutoff
end ADM.Quantum.Bargmann
