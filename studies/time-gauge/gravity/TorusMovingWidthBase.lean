import TorusMovingSpeed

/-! # The clipping estimate in terms of the reference velocity -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas frame_read wave)
open LatticeAtlas (atom_pack envelope envelope_pos)
open LatticeLift (field_pair)
open TensorForm (Index)
open Osgood
open Real (exp)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε t : ℝ} {u : Atlas s c} {γ : ℝ → Input}

/-- The absolute velocity at one signed standing coordinate, in the stored
sequence norm (the physical Fourier coefficient divided by the envelope). -/
def storedRate (v : Input) (j : Index) : ℝ :=
  |v.2.1.2 j| + |v.2.2.2 j|

/-- The two standing coordinates share one frequency and envelope. -/
def storedWeight (v : Input) (i : Site) : ℝ :=
  TensorForm.K (idx i 0)^6 * (storedRate v (idx i 0) + storedRate v (idx i 1))

namespace Segment
variable (q : Segment u a T ε γ)
include q

/-- The Hamilton equations convert the physical differential into the
weighted stored velocity exactly, before any summation. -/
theorem speed_eq (ht : |t| ≤ T) (i : Site) :
    speedSum u (γ t) i = storedWeight (deriv γ t) i := by
  obtain ⟨_,v,hv,hr⟩ := q.solution t (q.in_time ht)
  rw [hv.deriv]
  have hp (k : Fin 2) : clockJet u (γ t) (0,0,wave i k) =
      LatticeAtlas.coefficient v.2.1.2 (idx i k) := by
    have e := hr.position.2 (idx i k)
    rw [← field_pair,atom_pack,frame_read] at e
    exact e.symm
  have hx (k : Fin 2) : -clockJet u (γ t) (0,wave i k,0) =
      LatticeAtlas.coefficient v.2.2.2 (idx i k) := by
    have e := hr.momentum.2 (idx i k)
    rw [← field_pair,atom_pack,frame_read,TorusAtlas.Atlas.force,neg_mul] at e
    exact e.symm
  have hx' (k : Fin 2) : |clockJet u (γ t) (0,wave i k,0)| =
      |LatticeAtlas.coefficient v.2.2.2 (idx i k)| := by rw [← hx,abs_neg]
  have he : envelope (idx i 1) = envelope (idx i 0) := rfl
  simp only [speedSum,storedWeight,storedRate,magBand,posBand,momBand,basisBand,hx',hp,
    LatticeAtlas.coefficient,abs_mul,abs_of_pos (envelope_pos _),he]
  have hn := envelope_pos (idx i 0)
  field_simp
  ring

/-- A uniform bound on the weighted ℓ¹ velocity is necessary and sufficient.
The five homogeneous pairs need no extra hypothesis on a compact segment. -/
theorem speed_iff : (∃ V, Speed u T γ V) ↔
    ∃ C : ℝ, ∀ t, |t| ≤ T → ∃ D : ℝ, HasSum (storedWeight (deriv γ t)) D ∧ D ≤ C := by
  have he (r : ℝ) (hr : |r| ≤ T) : speedSum u (γ r) = storedWeight (deriv γ r) :=
    funext (q.speed_eq hr)
  constructor
  · rintro ⟨V,hV⟩
    refine ⟨V,fun r hr => ?_⟩
    rw [← he r hr]
    exact hV.wave r hr
  rintro ⟨C,hC⟩
  let G (r : ℝ) := ∑ g : Fin 5, magBand (clockJet u (γ r)) (.inl g)
  have hg : ContinuousOn G (Icc (-T) T) := by
    refine continuousOn_finset_sum _ fun g _ r hr => ?_
    have h := q.in_time (abs_le.mpr hr)
    have hd : ContinuousAt (fun τ => clockJet u (γ τ)) r :=
      (clockJet_smooth (q.solution r h).1).continuousAt.comp (q.smooth r h).continuousAt
    have ha (v : Input) : ContinuousAt (fun τ => |clockJet u (γ τ) v|) r :=
      (hd.clm_apply continuousAt_const).abs
    exact (((ha _).add (ha _)).add ((ha _).add (ha _))).continuousWithinAt
  have hK : IsCompact (Icc (-T) T) := isCompact_Icc
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hg
  refine ⟨max 1 (max B C),le_max_left _ _,?_,?_⟩
  · intro r hr g
    have h : magBand (clockJet u (γ r)) (.inl g) ≤ G r :=
      Finset.single_le_sum (f:=fun j => magBand (clockJet u (γ r)) (.inl j))
        (fun _ _ => magBand_nonneg _ _) (Finset.mem_univ g)
    exact h.trans ((le_abs_self _).trans ((hB r (abs_le.mp hr)).trans
      ((le_max_left _ _).trans (le_max_right _ _))))
  · intro r hr
    obtain ⟨D,hD,hb⟩ := hC r hr
    rw [he r hr]
    exact ⟨D,hD,hb.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

#print axioms speed_eq
#print axioms speed_iff

end Segment
end ADM.Quantum.Motion.Moving
