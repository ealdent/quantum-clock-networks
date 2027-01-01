import GowdyCrossVolumeFormBase

/-! # Changing the log-length momentum at the initial slice

Both volume readings translate by the same constant on every positive
area slice. The fields in the two developments may be chosen independently.
-/
noncomputable section
namespace ADM.Gowdy.Cross.VolumeForm
open Real Cauchy Canonical
open ArealForm (u)
open ArealReduction (piAt)
open ArealCanonical (Q P)
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {ε L R m n : ℝ} {φ ψ γ δ : Field} {d j : Data}

theorem development_shift {φ' ψ' : Field} {S : ℝ}
    (h : Canonical.Development ε L R m d j φ ψ γ)
    (k : Canonical.Development ε L R n d j φ' ψ' δ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (hS : 0 < S) :
    geometric L S φ ψ γ = geometric L S φ' ψ' δ + (m-n)/(4*π*ε*L) ∧
    arithmetic L S φ ψ γ = arithmetic L S φ' ψ' δ + (m-n)/(4*π*ε*L) := by
  have hw := (pair_iff hε hL h.phi h.psi).mpr (h.metric.waves hL h.phi h.psi)
  obtain ⟨hg,_,hp⟩ := h.slice.recover hε hL hR h.phi h.psi h.period_phi h.period_psi
    hw ((translation_eq d j).trans (h.admissible hL hR).2.2) n
  let a := Canonical.recover ε L R φ ψ n
  have h' : Canonical.Development ε L R n d j φ ψ a :=
    ⟨h.phi,h.psi,h.period_phi,h.period_psi,h.slice,hg,hp⟩
  obtain ⟨hf,_,ha⟩ := h'.unique k hε hL hR
  have eq (x : ℝ) : volume L φ ψ a (S/L,x) = volume L φ' ψ' δ (S/L,x) := by
    let p := (S/L,x)
    have hs : p ∈ halfPlane := div_pos hS hL
    change volume L φ ψ a p = volume L φ' ψ' δ p
    rw [volume,volume,det_eq,det_eq,base,base,hf hs,ha hs]
  have e := geometric_shift h.metric h'.metric hε hL hR hS h.phi h.psi
  have f := arithmetic_shift h.metric h'.metric hε hL hR hS h.phi h.psi
  rw [h.scale,h'.scale] at e f
  refine ⟨e.trans ?_,f.trans ?_⟩
  · simp_rw [geometric,eq]
  · simp_rw [arithmetic,totalVolume,eq]

/-- Pointwise choice of developments is enough for the momentum derivative. -/
theorem development_rate {S : ℝ} {f g a : ℝ → Field}
    (h : ∀ t, Canonical.Development ε L R t d j (f t) (g t) (a t))
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (hS : 0 < S) (m : ℝ) :
    HasDerivAt (fun t => geometric L S (f t) (g t) (a t)) (1/(4*π*ε*L)) m ∧
    HasDerivAt (fun t => arithmetic L S (f t) (g t) (a t)) (1/(4*π*ε*L)) m := by
  have he (t : ℝ) := development_shift (h t) (h m) hε hL hR hS
  have hp := ((hasDerivAt_id' m).sub_const m).div_const (4*π*ε*L)
  constructor
  · exact (hp.const_add (geometric L S (f m) (g m) (a m))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (he t).1)
  · exact (hp.const_add (arithmetic L S (f m) (g m) (a m))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (he t).2)

#print axioms development_shift
#print axioms development_rate

end ADM.Gowdy.Cross.VolumeForm
