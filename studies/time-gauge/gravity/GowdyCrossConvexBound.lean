import GowdyCrossConvexRate

/-! # Comparison of rescaled energies at arbitrary positive times -/
noncomputable section
namespace ADM.Gowdy.Cross.Convex
open Real Canonical Set
set_option maxHeartbeats 700000

variable {φ ψ : Field} {s t : ℝ}

theorem E_deriv_bounds (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (ht : 0 < t) :
    0 ≤ deriv (E φ ψ) t ∧ deriv (E φ ψ) t ≤ (2/t) * E φ ψ t := by
  rw [(E_rate hφ hψ hw hf hh ht).deriv]
  exact ⟨growth_nonneg φ ψ ht,growth_le hφ hψ ht⟩

theorem E_mono (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hf : Periodic φ) (hh : Periodic ψ) :
    MonotoneOn (E φ ψ) (Ioi 0) := by
  have hd (u : ℝ) (hu : 0 < u) := E_rate hφ hψ hw hf hh hu
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _) (f' := growth φ ψ)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).hasDerivWithinAt)
    (fun _ hu => growth_nonneg φ ψ (interior_subset hu))

theorem ratio_anti (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hf : Periodic φ) (hh : Periodic ψ) :
    AntitoneOn (fun t => E φ ψ t / t^2) (Ioi 0) := by
  have hd (u : ℝ) (hu : 0 < u) := ratio_rate hφ hψ hw hf hh hu
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (f' := fun u => -((∫ x in 0..2*π, remainder φ ψ (u,x)) / u))
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).hasDerivWithinAt) ?_
  intro u hu
  have ht : 0 < u := interior_subset hu
  exact neg_nonpos.mpr (div_nonneg (intervalIntegral.integral_nonneg
    (by positivity) (fun x _ => remainder_nonneg φ ψ (p := (u,x)) ht)) ht.le)

theorem comparison (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (hs : 0 < s) (hst : s ≤ t) :
    E φ ψ s ≤ E φ ψ t ∧ E φ ψ t ≤ (t/s)^2 * E φ ψ s := by
  have ht := hs.trans_le hst
  refine ⟨E_mono hφ hψ hw hf hh hs ht hst,?_⟩
  have he : E φ ψ t / t^2 ≤ E φ ψ s / s^2 := ratio_anti hφ hψ hw hf hh hs ht hst
  field_simp at he ⊢
  exact he

theorem E_zero (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (hs : 0 < s) (hz : E φ ψ s = 0)
    (ht : 0 < t) : E φ ψ t = 0 := by
  refine le_antisymm ?_ (E_nonneg φ ψ ht)
  rcases le_total t s with h|h
  · exact (E_mono hφ hψ hw hf hh ht hs h).trans_eq hz
  · exact (comparison hφ hψ hw hf hh hs h).2.trans_eq (by rw [hz,mul_zero])

theorem E_pos (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (hs : 0 < s) (hE : 0 < E φ ψ s)
    (ht : 0 < t) : 0 < E φ ψ t := by
  exact (E_nonneg φ ψ ht).lt_of_ne fun h => hE.ne' (E_zero hφ hψ hw hf hh ht h.symm hs)

#print axioms E_deriv_bounds
#print axioms E_mono
#print axioms ratio_anti
#print axioms comparison
#print axioms E_zero
#print axioms E_pos
end ADM.Gowdy.Cross.Convex
