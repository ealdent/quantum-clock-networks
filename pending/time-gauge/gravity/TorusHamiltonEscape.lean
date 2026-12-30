import TorusHamiltonFailure
import TorusMix

/-! # Every finite complete set of polarizations with two propagation directions fails a full ADM test -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Hamilton
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open EinsteinKinetic (MatJet)
open LatticeShear (generator)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

open Response (metricRate)
open Mix (includeData include_apply up_field)
variable {S T : Finset Site} {s s' c r : ℝ} (u : Chart S s c) (v : Chart T s' c)
  (h : S ⊆ T) {d w : Input S} {N : R} {X : Vec R}

open Mix (HasRay Skips Independent Saturated together incoming sensor)
open TensorForm (Ray)
variable {p q : Ray}

def Escapes (r : ℝ) (hp : HasRay S p) (hq : HasRay S q) : Prop :=
  ∀ᶠ a in 𝓝[≠] (0:ℝ),
    let d := Mix.initial r (incoming hp hq) a
    Inside s u.t d ∧ LatticeExact.Vacuum c (u.z d) (u.W d) ∧
    ∀ (N : R) (_ : N ≠ 0) (X : Vec R),
      ¬ Possible u d (Real.exp (2*r) • sensor p q) N X

theorem missing_sum (hu : Inside s u.t ((r,0,0) : Input S))
    (hp : HasRay S p) (hq : HasRay S q) (hi : Independent p q)
    (hs : Skips S (together p q)) : Escapes u r hp hq := by
  let A := Mix.enlarge S (together p q)
  let h : S ⊆ A := Mix.subset_enlarge _ _
  have ht : HasRay A (together p q) := Mix.has_enlarge _ _
  obtain ⟨v⟩ := chart_exists A r u.branch
  have hv := v.near.self_of_nhds
  have hr := Mix.channel_rate h hp hq ht hi v hv
  have hn : 4/c * Real.exp (-(3*r)) * Mix.strength p q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) u.branch) (Real.exp_pos _).ne')
      (Mix.strength_pos hi).ne'
  have hu' := (Mix.init_limit r (incoming hp hq)).eventually hu.nhds
  have hv' := (Mix.init_limit r (Mix.up h (incoming hp hq))).eventually hv.nhds
  filter_upwards [mem_nhdsWithin_of_mem_nhds hu',mem_nhdsWithin_of_mem_nhds hv',
    hr.eventually (eventually_ne_nhds hn)] with a ha hv₀ hne

  refine ⟨ha,(u.vacuum_iff ha).mpr (Mix.neutral ..),?_⟩
  intro N hN X
  rw [← Mix.include_initial] at hv₀
  have ho (y : Coord S) : coordPair (Mix.up h y) (Mix.outgoing ht) = 0 := by
    rw [← field_pair,pair_comm,up_field,Mix.field_outgoing,Mix.sensor_blind hs]
  have he := impossible u v h ha hv₀ ho (fun he => hne (by
    change coordPair (Response.flow v (includeData h (r,0,a • incoming hp hq))).2.2
      (Mix.outgoing ht) / a^2 = 0
    rw [he,zero_div])) (X:=X) hN
  rw [test,Mix.field_outgoing] at he
  exact he

theorem obstruction (hu : Inside s u.t ((r,0,0) : Input S))
    (hs : Saturated S) (hp : HasRay S p) (hq : HasRay S q) (hi : Independent p q) :
    ∃ (k : Ray) (hk : HasRay S k), Independent p k ∧ Skips S (together p k) ∧
      Escapes u r hp hk := by
  obtain ⟨k,hk,hi',hm⟩ := Mix.omitted_sum hs hq hi
  exact ⟨k,hk,hi',hm,missing_sum u hu hp hk hi' hm⟩

open HJ.TensorCubic.Loop (sites)
theorem every_radius {n : ℕ} (hn : 0 < n) (a : Chart (sites n) r c) :
    Escapes a r (Mix.edge_member hn) (Mix.low_member hn) :=
  missing_sum a a.near.self_of_nhds _ _ (Mix.edge_independent hn) (Mix.edge_skips hn)

#print axioms missing_sum
#print axioms obstruction
#print axioms every_radius

end ADM.Quantum.TorusModuli.Hamilton
