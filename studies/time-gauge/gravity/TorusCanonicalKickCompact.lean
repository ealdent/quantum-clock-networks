import TorusCanonicalKickBase

/-! # Compact sets of intermediate states for a translated meter -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral End)
open ADM.Slice (X kick kick_norm kick_unitary kick_intertwine)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Bounded (meter_sa meter_uniform meterBound)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

namespace Kick
open Fock (spatial)
open Measurement (epoch)
variable {s c a δ : ℝ} {K : Set Fock.Space} {Z : Set X}

theorem origin (N : ℕ) (p : Profile δ) (b : Slot) (l t : ℝ) (y : X) (x : Fock.Space) :
    kick l (Fock.Bounded.meter N p b t y) x =
      Fock.flow (-t) (spatial (-y) (kick l (Fock.Bounded.meter N p b 0 0) (spatial y (Fock.flow t x)))) := by
  let W : Device := Fock.flow (-t) * (spatial (-y)).toContinuousLinearMap
  have hW : W * Fock.Bounded.meter N p b 0 0 = Fock.Bounded.meter N p b t y * W := by
    refine ContinuousLinearMap.ext fun v => ?_
    simpa only [zero_add] using Fock.Bounded.meter_cov N p b 0 t 0 y v
  have h := DFunLike.congr_fun (kick_intertwine l hW) (spatial y (Fock.flow t x))
  change Fock.flow (-t) (spatial (-y) (kick l (Fock.Bounded.meter N p b 0 0) (spatial y (Fock.flow t x)))) =
    kick l (Fock.Bounded.meter N p b t y) (Fock.flow (-t) (spatial (-y) (spatial y (Fock.flow t x)))) at h
  rw [← Fock.spatial_add,neg_add_cancel,Fock.spatial_zero,← ContinuousLinearMap.mul_apply (Fock.flow (-t)) (Fock.flow t),
    ← Fock.flow_law.add,neg_add_cancel,Fock.flow_law.zero,ContinuousLinearMap.one_apply] at h
  exact h.symm

theorem epoch_continuous (s c : ℝ) : Continuous (epoch s c) := by
  have hc : Continuous (HJ.Flow.DeSitter.eta c) :=
    continuous_iff_continuousAt.mpr fun t => (HJ.Flow.DeSitter.eta_deriv c t).continuousAt
  exact hc.comp (show Continuous (Weyl.proper s c) by unfold Weyl.proper; fun_prop)

theorem launch_compact (s c a : ℝ) (hZ : IsCompact Z) (hK : IsCompact K) :
    ∃ Y : Set Fock.Space, IsCompact Y ∧ ∀ (t : Reading a), ∀ y ∈ Z, ∀ x ∈ K,
      spatial y (Fock.flow (epoch s c t) x) ∈ Y := by
  have hT := (isCompact_Icc (a:= -a) (b:=a)).image (epoch_continuous s c)
  have hY := (hZ.prod ((hT.prod hK).image Fock.flow_law.joint)).image Fock.spatial_joint
  refine ⟨_,hY,fun t y hy x hx => ?_⟩
  exact ⟨(y,_),⟨hy,⟨(epoch s c t,x),⟨mem_image_of_mem _ (abs_le.mp t.property),hx⟩,rfl⟩⟩,rfl⟩

theorem stage_compact (N : ℕ) (p : Profile δ) (b : Slot) (s c a C : ℝ)
    (hZ : IsCompact Z) (hK : IsCompact K) :
    ∃ Y : Set Fock.Space, IsCompact Y ∧ ∀ (t : Reading a), ∀ y ∈ Z, ∀ x ∈ K, ∀ l : ℝ, |l| ≤ C →
      kick l (Fock.Bounded.meter N p b (epoch s c t) y) x ∈ Y := by
  obtain ⟨W,hW,hw⟩ := launch_compact s c a hZ hK
  have hk : Continuous (fun l => kick l (Fock.Bounded.meter N p b 0 0)) :=
    continuous_iff_continuousAt.mpr fun l =>
      (ADM.Slice.GroupLaw.phase_deriv (Fock.Bounded.meter N p b 0 0) l).continuousAt
  have hstage := (isCompact_Icc (a:= -C) (b:=C)).prod hW
  have hV := hstage.image ((hk.comp continuous_fst).clm_apply continuous_snd)
  have hT := (isCompact_Icc (a:= -a) (b:=a)).image (epoch_continuous s c).neg
  have hY := (hT.prod (((hZ.image continuous_neg).prod hV).image Fock.spatial_joint)).image
    Fock.flow_law.joint
  refine ⟨_,hY,fun t y hy x hx l hl => ?_⟩
  rw [origin]
  exact ⟨(-epoch s c t,_),⟨mem_image_of_mem _ (abs_le.mp t.property),
    ⟨(-y,_),⟨mem_image_of_mem _ hy,⟨(l,_),⟨abs_le.mp hl,hw t y hy x hx⟩,rfl⟩⟩,rfl⟩⟩,rfl⟩

#print axioms origin
#print axioms launch_compact
#print axioms stage_compact
end Kick

end ADM.Quantum.Osgood.Quadratic.Canonical
