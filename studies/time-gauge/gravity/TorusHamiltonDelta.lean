import TorusHamiltonPolar

/-! # Exact mixed variation on a smooth periodic path -/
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


/-- Differentiate the **difference**. The proof never needs a formula
for the pointwise curvature derivative or for an inverse derivative. -/
theorem delta_generator (c : ℝ) (z : ℝ → Q) (P : ℝ → Tensor R)
    (hs : ∀ t, Sym (P t)) {p q W : Tensor R} {w : R}
    (N : R) (X : Vec R) (hq : MatJet (fun t => (g (z t)).q) q)
    (hw : JetVariation (fun t => (g (z t)).w) w) (hp : MatJet P p)
    (hπ : MatJet (fun t => (initial (z t) c (P t) (hs t)).P) W) :
    HasDerivAt (fun t => generator c N X (P t) (hs t) (z t) -
      generator c N X (P 0) (hs 0) (z t))
      (avg (pair p (motion (z 0) N X (initial (z 0) c (P 0) (hs 0)).P))) 0 := by
  have hold : MatJet (fun t => (initial (z t) c (P 0) (hs 0)).P) (W - (p-0)) := by
    have h := hπ.sub (hp.sub (MatJet.const (P 0)))
    have he : (fun t => (initial (z t) c (P t) (hs t)).P - (P t - P 0)) =
        (fun t => (initial (z t) c (P 0) (hs 0)).P) := by
      funext t
      simp only [initial]
      abel
    rw [he] at h
    exact h
  obtain ⟨a,ha⟩ := motion_jet N X hq hw hπ
  obtain ⟨b,hb⟩ := motion_jet N X hq hw hold
  have h := (central hp (ha.add hb) rfl).const_mul (1/2)
  simp only [← difference] at h
  rw [pair_add,map_add] at h
  convert h using 1
  · funext t
    ring
  · ring

#print axioms delta_generator

end ADM.Quantum.TorusModuli.Hamilton
