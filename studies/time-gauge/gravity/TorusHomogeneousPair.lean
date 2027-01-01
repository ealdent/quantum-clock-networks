import TorusHomogeneousWave

/-! # Differentiating the true momentum projection, including the scale term -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeLift LatticeReduced
open LatticeAtlas (Free Sequence coefficient site)
open TorusModuli (Hom Input)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open EinsteinKinetic (MatJet)
open TorusMetric
open Project (Matches)
variable {v : State}

/-- Reduced Hamilton equations tested against every standing mode and every shear.
The lift below works for any atlas curve satisfying these tests. -/
structure Rate (u : Atlas s c) (d v : State) : Prop where
  scale : v.1 = 1
  position : Matches (u.velocity d) (frame v.2.1)
  momentum : Matches (u.force d) (frame v.2.2)

private theorem scaled_mean (hd : Ball s u.t d) {F : Tensor R} (hf : Free F) :
    Real.exp (2*d.1) * avg (pair (u.P d) F) = avg (pair (frame d.2.2) F) := by
  simpa only [pair_rate,map_smul,smul_eq_mul] using average_free u hd hf

/-- The derivative of the projected, scaled momentum is the momentum projection
of the derivative plus the scale correction, tested against any smooth TT field. -/
theorem momentum_projection (hd : Ball s u.t d) (hv : v.1 = 1)
    {T : Tensor R} (hT : MatJet (fun t : ℝ => u.P (d + t • v)) T)
    {F : Tensor R} (hf : Free F) :
    avg (pair F (momentumField d T)) = avg (pair F (frame v.2.2)) := by
  have hp := (pair_jet hT (MatJet.const F)).base.average
  simp only [pair_zero,add_zero] at hp
  have he : HasDerivAt (fun t : ℝ => Real.exp (2*(d.1 + t)))
      (Real.exp (2*d.1) * 2) 0 := by
    simpa only [mul_one,add_zero] using
      (((hasDerivAt_id' (0:ℝ)).const_add d.1).const_mul 2).exp
  have hs := he.mul hp
  have hc : HasDerivAt (fun t : ℝ => d + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add d
  have hl := hc.continuousAt.eventually (show ∀ᶠ y in 𝓝 (d + (0:ℝ) • v),
      Ball s u.t y by simpa using hd.nhds)
  have hm : (fun t : ℝ => avg (pair (frame d.2.2) F) + t * avg (pair (frame v.2.2) F)) =ᶠ[𝓝 0]
      (fun t : ℝ => Real.exp (2*(d.1+t)) * avg (pair (u.P (d + t • v)) F)) := by
    filter_upwards [hl] with t ht
    have h := scaled_mean ht hf
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,hv,mul_one,
      map_add frame,map_smul frame,add_pair,rate_pair,map_add,map_smul] at h
    exact h.symm
  have heq := (hs.congr_of_eventuallyEq hm).unique
    (((hasDerivAt_id' (0:ℝ)).mul_const _).const_add _)
  simp only [zero_smul,add_zero,one_mul] at heq
  rw [pair_comm,pair_comm F,momentumField,add_pair,rate_pair,rate_pair,map_add,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,← scaled_mean hd hf]
  linarith only [heq]

theorem Rate.reduced (hr : Rate u d v) (hd : Ball s u.t d)
    {T : Tensor R} (hT : MatJet (fun t : ℝ => u.P (d + t • v)) T) :
    Reduced u d (frame v.2.1) T := by
  refine ⟨frame_free _,hr.position,?_,?_⟩
  · intro j
    have hf := frame_free (shearUnit j)
    rw [Project.frame_shear] at hf
    rw [momentum_projection hd hr.scale hT hf,hr.momentum.1]
  · intro i
    rw [momentum_projection hd hr.scale hT (LatticeAtlas.atom_free i),hr.momentum.2]

#print axioms momentum_projection
#print axioms Rate.reduced

end ADM.Quantum.TorusAtlas.Homogeneous
