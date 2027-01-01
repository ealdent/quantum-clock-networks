import LatticeQuotientRecover

/-!
Physical consequences for the actual chart evolution. Starting data and
conclusions can be supplied by the reconstructed metric and momentum.
-/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Filter Set
open LocalHessian (phase)
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

variable {S : Finset Site} {s c : ℝ}
open LatticeExact (Vacuum)
variable (u : Chart S s c) {γ η : ℝ → Input S} {p q ε : ℝ} {U : Set ℝ} {d : Input S}

/-- The physical uniqueness statement uses no Fourier labels from the
initial or final translation witnesses. -/
theorem Chart.physical_orbit_unique (hc : IsPreconnected U)
    (hγ : ∀ t ∈ U, UnitCharacteristic u γ t)
    (hη : ∀ t ∈ U, UnitCharacteristic u η t)
    (hp : p ∈ U) {a : Point}
    (hq : u.q (γ p) = shifted a (u.q (η p)))
    (hw : (u.W (γ p)).P = shifted a (u.W (η p)).P) :
    ∀ r ∈ U, ∃ b, u.q (γ r) = shifted b (u.q (η r)) ∧
      (u.W (γ r)).P = shifted b (u.W (η r)).P ∧ u.H (γ r) = u.H (η r) ∧
      moment (γ r) = moment (η r) := by
  have h := (u.same_orbit_iff (hγ p hp).inside (hη p hp).inside).mpr ⟨a,hq,hw⟩
  intro r hr
  obtain ⟨b,_,hb⟩ := u.same_orbit_data (hγ r hr).inside (hη r hr).inside
    (u.orbit_unique hc hγ hη hp h r hr)
  exact ⟨b,hb⟩

theorem History.unit_path (h : History u d ε γ) (ht : p ∈ Ioo (d.1-ε) (d.1+ε)) :
    UnitCharacteristic u γ p :=
  ⟨(h.ode p ht).differentiableAt,h.admissible p ht,History.tangent u h ht⟩

/-- Compare a general characteristic starting at the same physical point
with the canonical history. The competitor may have a shorter lifetime. -/
theorem History.orbit_match (h : History u d ε γ) (hc : IsPreconnected U)
    (hη : ∀ t ∈ U, UnitCharacteristic u η t) (hstart : d.1 ∈ U)
    (he : SameOrbit (η d.1) d)
    (hp : p ∈ U) (ht : p ∈ Ioo (d.1-ε) (d.1+ε)) :
    SameOrbit (η p) (γ p) := by
  have hi := hc.ordConnected.uIcc_subset hstart hp
  have hk := isPreconnected_Ioo.ordConnected.uIcc_subset h.start_mem ht
  apply u.orbit_unique isPreconnected_uIcc (fun r hr => hη r (hi hr))
    (fun r hr => History.unit_path u h (hk hr)) left_mem_uIcc _ p right_mem_uIcc
  rwa [h.initial]

/-- The Noether charges, vacuum property and geometric clock reading
of the canonical solution apply to every admissible representative. -/
theorem History.orbit_read (h : History u d ε γ) (hc : IsPreconnected U)
    (hη : ∀ t ∈ U, UnitCharacteristic u η t) (hstart : d.1 ∈ U)
    (he : SameOrbit (η d.1) d)
    (hp : p ∈ U) (ht : p ∈ Ioo (d.1-ε) (d.1+ε)) :
    moment (η p) = moment d ∧
    (Vacuum c (u.z (η p)) (u.W (η p)) ↔ moment d = 0) ∧
    ∀ x b : Point, scaleAt x (shifted b (u.q (η p))) = p := by
  obtain ⟨a,ha⟩ := History.orbit_match u h hc hη hstart he hp ht
  have hm : moment (η p) = moment d := by rw [ha,moment_action,h.conserved p ht]
  refine ⟨hm,by rw [u.vacuum_iff (hη p hp).inside,hm],?_⟩
  intro x b
  rw [shifted_scaleAt,u.scale_read (hη p hp).inside,ha]
  exact h.scale p ht

#print axioms Chart.physical_orbit_unique
#print axioms History.orbit_match
#print axioms History.orbit_read
end ADM.Quantum.LatticeChart
