import LapseDressRay

/-! # A single weighted normal on smooth metric samples -/
noncomputable section
namespace ADM.LapseShell.Dressing
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open Wheeler MovingGauge.Horizontal.Kinetic.Bounded

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A D : Ω → R →ₗ[ℝ] ℝ}
  {d : Cap.Density Ω} {κ β : ℝ}
  {T : Ω → R} {l m : R} (P : Patch l m)

open Dual.Split
open One
open LocalHessian (Lattice)
variable {e : R} {r : ℝ} {k : Lattice} {q : Cap.Ensemble Ω}

theorem no_vector [CompleteSpace F] (h : One.Readout u (One.field d))
    (hs : One.Sym u l) (ht : Tables u d T l κ) (hk : κ ≠ 0)
    (hp : ∀ z y, 0 < eval y (T z)) (he : One.Window l e r)
    {x : Point} (hh : eval x e ≠ 0) (hv : ∀ z, SmoothAt (One.field d z) e)
    (hn : k ≠ 0) : u.ψ.val = 0 := by
  obtain ⟨m,w⟩ := One.spectral h hs
  have hc := family ht hk hp he (cosRay_le k)
  have hs' := family ht hk hp he (sinRay_le k)
  apply Lp.ext
  filter_upwards [w.ray he.small hc hs',Lp.coeFn_zero F 2 μ] with z hz hz'
  rw [hz',Pi.zero_apply]
  by_contra hy
  have he' : 0 < r * avg (l*e*e*T z) := by
    rw [← smul_eq_mul,← map_smul]
    refine avg_pos_of_point _ (fun y => ?_) x ?_
    · rw [map_smul,smul_eq_mul,map_mul,← mul_assoc]
      exact mul_nonneg (he.nonneg_sq _) (hp _ _).le
    · rw [map_smul,smul_eq_mul,map_mul,← mul_assoc]
      exact mul_pos (he.sign_sq _ hh) (hp _ _)
  have hρ : 0 < ρ u.ψ.val z := sq_pos_of_pos (norm_pos_iff.mpr hy)
  obtain ⟨p,hu⟩ := hv z
  obtain ⟨h₁,h₂⟩ := rapid_pair hn p
  obtain ⟨n,h₃,h₄,h₅⟩ :=
    ((hz _ (mul_pos he' hρ)).and ((h₁ (m+2)).and (h₂ (m+2)))).exists
  have hd := h₃ (two _ hk _ _).ge
  simp only [One.C,One.S,hu] at hd
  exact hd.elim (not_lt.mpr h₄) (not_lt.mpr h₅)

theorem single [CompleteSpace F] {B : L} (h : One.Acts u q) (hs : One.Sym u l)
    (hx : u.ψ.val ≠ 0) (hp : Positive B) (hk : κ ≠ 0)
    (ht : Tables u q.volume (target q B) l κ) : l = 0 := by
  apply eval_ext
  intro x
  rw [map_zero]
  by_contra hl
  obtain ⟨e,r,he,hx'⟩ := One.locate hl
  exact hx (no_vector (One.represented h hs).readout hs ht hk (target_pos _ _ hp) he
    (hx'.trans_ne one_ne_zero) (fun z => metric_smooth q z e) (one_ne_zero : (1:Lattice) ≠ 0))

#print axioms no_vector
#print axioms single

end ADM.LapseShell.Dressing
