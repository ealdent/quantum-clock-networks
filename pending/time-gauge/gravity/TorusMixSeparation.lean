import TorusMixGeneral
import LatticeQuotientGeometry

/-! # Every finite angularly nontrivial full-polarization cutoff has an escaping trajectory -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Mix
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open ScaleTT (waveRay₁ waveRay₂ waveRay₃ waveSites waveSum rayCosine)
open EinsteinVertex (wave₁ wave₂ wave₃ k₁ k₂ k₃ A₁ A₂ A₃)
open LatticeTT (TT tensor freq)
open LatticeShear (bending)
open LatticeCharge (idx)
open LatticeLift
open Response (Evolution window)

open TensorForm (Ray forward_ne)
open EinsteinVertex.Collinear (direction forward_sum)
open LatticeTT (Lattice)

variable {S T : Finset Site} {p q : Ray} {s r c : ℝ}
variable {s' : ℝ}

/-- A difference of shifted momenta rules out simultaneous equality of
the metric and the full ADM momentum in the same translated frame. -/
theorem different_data (u : Chart S s c) (v : Chart T s' c) (x : Input S)
    (y : Input T) (a : Point) (hp : v.P y ≠ LatticeChart.shifted a (u.P x)) :
    ¬ (v.q y = LatticeChart.shifted a (u.q x) ∧
      (v.W y).P = LatticeChart.shifted a (u.W x).P) := by
  rintro ⟨hq,hw⟩
  have hv := LatticeChart.translated_volumeCovector (z := v.z y) (w := u.z x) hq
  change c • (volumeCovector (v.z y) 1).1 + v.P y =
    LatticeChart.shifted a (c • (volumeCovector (u.z x) 1).1 + u.P x) at hw
  rw [hv,LatticeChart.shifted_add,LatticeChart.shifted_scale] at hw
  have hP := congrArg (fun z : Tensor R =>
    z - c • LatticeChart.shifted a (volumeCovector (u.z x) 1).1) hw
  simp only [add_sub_cancel_left] at hP
  exact hp hP

/-- The initial data and all retained canonical velocities agree. The
omitted detector starts at zero, acquires a nonzero time derivative,
and separates the two physical momenta modulo torus translations. -/
def Separates (u : Chart S s c) (v : Chart T s' c) (h : S ⊆ T)
    (hp : HasRay S p) (hq : HasRay S q) (r : ℝ) : Prop :=
  ∃ (ε : ℝ) (_ : 0 < ε) (γ : ℝ → ℝ → Input S) (η : ℝ → ℝ → Input T),
    (∀ᶠ a in 𝓝 0, Experiment u v h (incoming hp hq) ε γ η r a) ∧
    Tendsto (fun a => deriv (fun t => reading v (sensor p q) (η a t)) 0 / a^2)
      (𝓝[≠] 0) (𝓝 (4/c * Real.exp (-(5*r)) * strength p q)) ∧
    (∀ᶠ a in 𝓝[≠] (0:ℝ),
      (∀ x : Coord S,
        coordPair (Response.flow u (γ a 0)).2.1 x =
          coordPair (Response.flow v (η a 0)).2.1 (up h x) ∧
        coordPair (Response.flow u (γ a 0)).2.2 x =
          coordPair (Response.flow v (η a 0)).2.2 (up h x)) ∧
      (∀ w : Input S, Response.flow v (η a 0) ≠ includeData h w) ∧
      reading v (sensor p q) (η a 0) = 0 ∧
      deriv (fun t => reading v (sensor p q) (η a t)) 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℝ), t ∈ window ε ∧
        (∀ z : Point, v.P (η a t) ≠ LatticeChart.shifted z (u.P (γ a t))) ∧
        ∀ (d : Input S) (z : Point), ¬ (v.q (η a t) = LatticeChart.shifted z (u.q d) ∧
          (v.W (η a t)).P = LatticeChart.shifted z (u.W d).P))

theorem separates (u : Chart S s c) (v : Chart T s' c) (h : S ⊆ T)
    (hu : Inside s u.t ((r,0,0) : Input S)) (hv : Inside s' v.t ((r,0,0) : Input T))
    (hp : HasRay S p) (hq : HasRay S q) (ht : HasRay T (together p q))
    (hi : Independent p q) (hm : Skips S (together p q)) : Separates u v h hp hq r := by
  obtain ⟨ε,hε,γ,η,he⟩ := experiment u v h hu hv (incoming hp hq)
  have hf := he.mono fun _ he' => he'.large
  refine ⟨ε,hε,γ,η,he,channel_reading h hp hq ht hi hm v hv hf,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds he,departure h hp hq ht hi hm v hv] with a ha hb
  obtain ⟨hd,ht'⟩ := hb.2 ε (η a) ha.large
  refine ⟨?_,?_,?_,hd,?_⟩
  · have hs := ha.small.inside 0 ha.small.start
    have hl := ha.large.inside 0 ha.large.start
    rw [ha.small.initial] at hs
    rw [ha.large.initial] at hl
    rw [ha.small.initial,ha.large.initial]
    exact retained_velocity u v h hs hl
  · rw [ha.large.initial]
    exact hb.1
  · rw [ha.large.initial,← field_outgoing ht,reading_eq,omitted_projection h ht hm,mul_zero]
  filter_upwards [ht'] with t he'
  exact ⟨he'.1,he'.2 S hm s u (γ a t),
    fun d z => different_data u v d _ z (he'.2 S hm s u d z)⟩

theorem saturated_enlarge (hs : Saturated S) (k : Ray) : Saturated (enlarge S k) := by
  rintro ⟨x,i⟩ hi j
  rcases Finset.mem_union.mp hi with hx|hx
  · exact subset_enlarge S k (hs _ hx j)
  have he : x = k := Finset.mem_singleton.mp (Finset.mem_product.mp hx).1
  subst x
  exact has_enlarge S k j

/-- A one-ray enlargement suffices. The second input is chosen from the
finite set, maximizing the dot product with the specified first input. -/
theorem any_saturated (hs : Saturated S) (hp : HasRay S p) (hq : HasRay S q)
    (hi : Independent p q) :
    ∃ (w : Ray) (hw : HasRay S w), Independent p w ∧ Skips S (together p w) ∧
      Saturated (enlarge S (together p w)) ∧ (enlarge S (together p w)).card = S.card + 2 ∧
      ∀ (r c : ℝ) (u : Chart S r c) (v : Chart (enlarge S (together p w)) r c),
        Separates u v (subset_enlarge S (together p w)) hp hw r := by
  obtain ⟨w,hw,hi',hm⟩ := omitted_sum hs hq hi
  refine ⟨w,hw,hi',hm,saturated_enlarge hs _,card_enlarge hm,?_⟩
  intro r c u v
  exact separates u v _ u.near.self_of_nhds v.near.self_of_nhds hp hw
    (has_enlarge _ _) hi' hm

#print axioms different_data
#print axioms separates
#print axioms any_saturated
end ADM.Quantum.TorusModuli.Mix
