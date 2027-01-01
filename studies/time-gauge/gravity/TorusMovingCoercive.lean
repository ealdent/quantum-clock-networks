import TorusMovingEstimate
import TorusMovingScalarBounds
import TorusMovingDiv
import TorusMovingKinetic
import TorusMovingTail

/-! # Local coercivity about every nearby wave and shear configuration -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Gauge Ball Coord frame)
open TorusLapse (Cap)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a ε η δ C K : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {X P B F : Tensor R} {f : R}

theorem lower_near (b : Gauge u) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ p in 𝓝 (diagonal s),
      p.1.1 = p.2.1 → Lower b p.1 p.2 K ε := by
  obtain ⟨K,hK,h⟩ := scalar_near u
  have hk := zero_lt_one.trans_le hK
  let A := Absorb.rate (4*K)
  have hA : 0 < A := Absorb.rate_pos (by positivity)
  let ε : ℝ := min (1/100000) (A/20000)
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have ht : 20000*ε ≤ A := by linarith only [show ε ≤ A/20000 from min_le_right _ _]
  have hD : 0 < A/5 := by positivity
  obtain ⟨η,hη,hk₁⟩ := kinetic_lower b hD
  refine ⟨K,hK,ε,he,?_⟩
  have hz := continuous_snd.tendsto (diagonal s)
  filter_upwards [u.near.prod_nhds u.near,hz.eventually (metric_jets u he),h ε he,
    hk₁,div_weak u hη,Curv.bounds b hD,mixed_small b (div_pos hD (by norm_num : (0:ℝ)<324)),
    rest_small b hD,hz.eventually (wind_jet_small b (div_pos hD hk))]
    with p hp hj hs ht₁ ht₂ hc hm hr hw hz'
  exact ⟨⟨hK,he.le,min_le_left _ _,ht,hp.1,hp.2,hz',hj.1,hj.2,hs⟩,
    fun f => ht₁ f (ht₂ f),hc.1,hm,hr,hw.1,hw.2⟩

theorem coercive (b : Gauge u) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ p in 𝓝 (diagonal s), p.1.1 = p.2.1 →
      energy u p.1 p.2 = corrected b p.1 p.2 ∧ Control u p.1 p.2 K := by
  obtain ⟨K,hK,ε,_,hp⟩ := lower_near b
  obtain ⟨S,hS,hO,h₀⟩ := mem_nhds_iff.mp hp
  have hv : ∀ᶠ p in 𝓝 (diagonal s), (p.2,p.2) ∈ S :=
    (continuous_snd.prodMk continuous_snd).continuousAt.eventually (hO.mem_nhds h₀)
  refine ⟨16+324*price K,by linarith only [price_nn K],?_⟩
  filter_upwards [hp,hv] with p h hvp hr
  have hn : ∀ᶠ e in 𝓝 p.2, (e,p.2) ∈ S :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually (hO.mem_nhds hvp)
  have hh := h hr
  have he := energy_eq b hh.data hh.ref (hn.mono fun e he r =>
    (show Lower b e p.2 K ε from hS (a:=(e,p.2)) he r).nonneg) hr
  exact ⟨he,hh.control he⟩

theorem control_near (u : Atlas s c) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ p in 𝓝 (diagonal s), p.1.1 = p.2.1 → Control u p.1 p.2 K := by
  obtain ⟨b⟩ := TorusAtlas.gauge_exists u
  obtain ⟨K,hK,h⟩ := coercive b
  exact ⟨K,hK,h.mono fun _ hp hr => (hp hr).2⟩

#print axioms lower_near
#print axioms coercive
#print axioms control_near

end ADM.Quantum.Motion.Moving
