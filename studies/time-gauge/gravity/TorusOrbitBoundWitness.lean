import TorusOrbitBoundScalar

/-! # A different approximate derivative may witness each accuracy -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

variable {ι : Type} {L : Filter ι} {Y : ι → ℝ → ℝ} {h : ι → ℝ}

theorem witness_limit (hd : 0 < D) (hc : 0 ≤ C) (ht : 0 ≤ T)
    (hy : ∀ᶠ j in L, ∀ t, |t| ≤ T → 0 ≤ Y j t)
    (hi : Tendsto (fun j => Y j 0) L (𝓝 0)) (hh : Tendsto h L (𝓝 0))
    (hw : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ j in L, 0 ≤ ε+M*h j ∧
      ∃ W K, Witness D C T ε (ε+M*h j) (Y j) W K) :
    UniformZero L T Y := by
  intro r hr
  have hv : 0 < min r (D/exp 1) := lt_min hr (by positivity)
  have hl : Tendsto (bound D C T) (𝓝[>] 0) (𝓝 0) :=
    (bound_near_zero D C T).mono_left nhdsWithin_le_nhds
  obtain ⟨A,hA,hs⟩ := (eventually_mem_nhdsWithin.and (hl.eventually (gt_mem_nhds hv))).exists
  have ha : 0 < A := hA
  have hs' : bound D C T A < min r (D/exp 1) := hs
  let ε := A / (4+T)
  have he : 0 < ε := div_pos ha (by positivity)
  have hlt : 3*ε+ε*T < A := by
    have eq : ε*(4+T) = A := div_mul_cancel₀ A (by positivity)
    linarith
  obtain ⟨M,hM⟩ := hw ε he
  have hk : Tendsto (fun j => Y j 0+3*ε+(ε+M*h j)*T) L (𝓝 (3*ε+ε*T)) := by
    simpa only [mul_zero,add_zero,zero_add] using
      (hi.add_const (3*ε)).add (((hh.const_mul M).const_add ε).mul_const T)
  filter_upwards [hy,hM,hk.eventually (gt_mem_nhds hlt)] with j hj hwj hj' t ht'
  obtain ⟨hn,W,K,hq⟩ := hwj
  rw [abs_of_nonneg (hj t ht')]
  exact (hq.control hd hc ha hn (le_of_lt hj') (lt_min_iff.mp hs').2.le ht').trans_lt
    (lt_min_iff.mp hs').1

theorem Law.tangent_bound {Ω : Type} [MeasurableSpace Ω] (P : Law Ω)
    {V W : Ω → ℝ} (hc : 0 ≤ C) (he : 0 ≤ ε) (hk : 0 ≤ η)
    (hf : P.Admissible V) (hg : P.Admissible W)
    (hv : ∀ z, TangentBound D C ε η (V z) (W z)) :
    TangentBound D C ε η (P.mean V) (P.mean W) := by
  intro r hr hu
  have hm := tilt_nonneg hc hr hu
  rw [mul_add,add_assoc]
  refine P.affine hf hg (by positivity) ?_
  intro z
  simpa only [mul_add,add_assoc] using hv z _ hr hu

#print axioms witness_limit
#print axioms Law.tangent_bound
end ADM.Quantum.Osgood
