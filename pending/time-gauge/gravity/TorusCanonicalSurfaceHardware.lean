import TorusCanonicalSurfaceBackAction

/-! # The rounded programs and the second test are finite-mode neutral operations -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}


variable {P : Apparatus ρ w D} {N : ℝ → ℕ} {b : Trial}
variable {h : ℝ} {n : ℕ} {r : ℝ} {x : Fock.Space} {y : ↥neutral}
open ADM.Slice.Block (join)
open Successive (fork outcome)

theorem table_mem (P : Apparatus ρ w D) (h : ℝ) (n : ℕ) (A : Table P h) (r : ℝ) :
    tableKick P h n A r ∈ instruments := by
  have hs := P.fixed_support h (tableField P h n A)
  rw [← table_eq] at hs
  exact mem_instruments.mpr ⟨_,Kick.supported hs r,Kick.supported_star hs (table_sa P h n A) r⟩

theorem Built.circuit (W : Built P h n b) (r : ℝ) (z : ↥neutral) :
    Causal.controlled (W.unitU r) W.unitV Complex.norm_I (join z 0) =
      join (Back.first (W.U r) W.V 0 z) (Back.first (W.U r) W.V 1 z) :=
  Causal.controlled_apply _ _ _ _

theorem Built.first_mem (W : Built P h n b) (r : ℝ) (i : Fin 2) :
    Back.first (W.U r) W.V i ∈ instruments := by
  have hu : W.U r ∈ instruments := table_mem _ _ _ _ _
  have hv : W.V ∈ instruments := table_mem _ _ _ _ _
  have h₁ := instruments.mul_mem hu hv
  have h₂ := instruments.smul_mem (instruments.mul_mem hv hu) Complex.I
  unfold Back.first Causal.arm
  split
  · exact instruments.smul_mem (instruments.add_mem h₁ h₂) _
  · exact instruments.smul_mem (instruments.sub_mem h₁ h₂) _

theorem Built.fork_mem (W : Built P h n b) (r : ℝ) (ζ : ℂ) (i : Fin 2) :
    fork (ζ • W.U r) i ∈ instruments := by
  have hu : W.U r ∈ instruments := table_mem _ _ _ _ _
  have hz := instruments.smul_mem hu ζ
  unfold fork
  split
  · exact instruments.smul_mem (instruments.add_mem instruments.one_mem hz) _
  · exact instruments.smul_mem (instruments.sub_mem instruments.one_mem hz) _

theorem Built.joint_mem (W : Built P h n b) (r : ℝ) (ζ : ℂ) (ij : Fin 2 × Fin 2) :
    Back.joint (W.U r) W.V ζ ij ∈ instruments ∧
      outcome (Back.joint (W.U r) W.V ζ) ij ∈ instruments := by
  have hm : Back.joint (W.U r) W.V ζ ij ∈ instruments :=
    instruments.mul_mem (W.fork_mem r ζ ij.2) (W.first_mem r ij.1)
  exact ⟨hm,instruments.mul_mem (instruments.star_mem' hm) hm⟩

theorem Built.joint_valid (W : Built P h n b) (r : ℝ) {ζ : ℂ} (hz : ‖ζ‖ = 1) :
    Pair.Sample.IsPOVM (fun i => outcome (Back.joint (W.U r) W.V ζ)
      ((Fintype.equivFin (Fin 2 × Fin 2)).symm i)) :=
  (Back.joint_complete (W.unitU r) W.unitV hz).valid

/-- The recorded marginal, including the lab phase conversion. -/
theorem Built.read_after (W : Built P h n b) (j : ℕ) (r : ℝ) (ζ : ℂ)
    (β : ScaleTT.Frame) (t : Reading a) (y : ↥neutral) :
    let z := arrived ρ w h β t y
    let L := Back.joint (W.U (r/j)) W.V ζ
    (∑ i, Pair.Sample.ev z (outcome L (i,0))) -
      (∑ i, Pair.Sample.ev z (outcome L (i,1))) = (ζ * (W.back j r β t y).discarded).re :=
  Back.read_after _ _ _ _

#print axioms table_mem
#print axioms Built.circuit
#print axioms Built.joint_mem
#print axioms Built.joint_valid
#print axioms Built.read_after
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
