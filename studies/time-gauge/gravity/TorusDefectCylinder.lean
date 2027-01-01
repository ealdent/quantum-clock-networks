import TorusDefectWeak

/-! # Every uniformly bounded test confined to fixed sites is regular -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite (End embed cylinderOp)
open TorusQuantum (Mode)
variable {j : I} {B : ℝ → End}

theorem fixed_probe (F : Finset Site) {S : Finset Site} (hF : F ⊆ S)
    (j : I) (θ h : ℝ) (f : (Mode F → ℂ) → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, |f z| ≤ C) (hi : ∀ m, Invariant (TorusQuantum.component m) f) :
    probe S j θ h * cylinderOp f hf hC hi = cylinderOp f hf hC hi * probe S j θ h := by
  apply ContinuousLinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have he (z : Labels) : turn (omitted S j) (θ*h) z ∘ embed F = z ∘ embed F := by
    funext m
    rcases m with g|⟨i,d⟩
    · simp [turn,Bargmann.phase,omitted]
    simp [turn,Bargmann.phase,omitted,hF i.property]
  have h0 (z : Labels) :
      |AntiWick.Infinite.cylinder f (turn (omitted S j) (θ*h) z) - AntiWick.Infinite.cylinder f z| ≤ 0 := by
    simp [AntiWick.Infinite.cylinder,he]
  have ht := commutator _ _ _ (AntiWick.Infinite.cylinder_measurable hf)
    (AntiWick.Infinite.cylinder_bound hC) (AntiWick.Infinite.cylinder_invariant hi) h0 x
  rw [zero_mul] at ht
  exact ht

theorem Regular.fixed (F : Finset Site) (j : I) (f : ℝ → (Mode F → ℂ) → ℝ)
    (hf : ∀ h, Measurable (f h)) {C : ℝ} (hC : ∀ h z, |f h z| ≤ C)
    (hi : ∀ h m, Invariant (TorusQuantum.component m) (f h)) :
    Regular j (fun h => cylinderOp (f h) (hf h) (hC h) (hi h)) := by
  refine ⟨⟨C,Eventually.of_forall fun h => AntiWick.Infinite.cylinder_norm _ _ _ _⟩,fun θ => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [large_sections.eventually (eventually_ge_atTop F)] with p hp
  rw [deviation,fixed_probe F hp,sub_self]
  exact (norm_zero (E:=End)).symm

theorem Regular.identity (j : I) : Regular j (fun _ => 1) := by
  refine ⟨⟨1,Eventually.of_forall fun h => ContinuousLinearMap.norm_id_le⟩,fun θ => ?_⟩
  refine tendsto_const_nhds.congr (fun p => ?_)
  rw [deviation,mul_one,one_mul,sub_self]
  exact (norm_zero (E:=End)).symm

#print axioms fixed_probe
#print axioms Regular.fixed
#print axioms Regular.identity

end ADM.Quantum.TorusAtlas.Clip.Defect
