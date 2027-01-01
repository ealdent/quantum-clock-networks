import TorusMetricField

/-! # Uniqueness of a unit rate gauge among all smooth lapse and shift fields -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open LatticeChart (Mat Family Cost Mcost)
open LatticeAtlas (Free)
open TorusLapse (Bounded lapse)
open TorusMetric
open TorusModuli.Hamilton (motion motion_eq)
open EinsteinKinetic (T size scaled_q size_mul size_cancel lie_size T_scale T_scaleR)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c : ℝ} {d : State} {u : Atlas s c} (b : Gauge u)

open TorusLapse (Cap Constant physical_unique with_mean)
theorem Gauge.unique (hd : Ball s u.t d) (N : R) (X : Vec R) :
    Free (residual u d N X) ↔ N = b.N d ∧ Constant (X - b.shift d) :=
  physical_unique u.branch (u.freeX d) (by norm_num : (0:ℝ) ≤ 1/1000) (by norm_num)
    (u.cap d) (u.cap_normal hd) (b.isFree hd)

theorem Gauge.mean_zero_unique (hd : Ball s u.t d) (N : R) (X : Vec R)
    (hm : ∀ i, avg (X i) = 0) :
    Free (residual u d N X) ↔ N = b.N d ∧ X = b.shift d := by
  constructor
  · intro h
    obtain ⟨hn,hx⟩ := (b.unique hd N X).mp h
    exact ⟨hn,with_mean hx (fun i => by rw [hm,b.zero])⟩
  · rintro ⟨rfl,rfl⟩
    exact b.isFree hd

theorem Gauge.independent (b' : Gauge u) (hd : Ball s u.t d) :
    b'.N d = b.N d ∧ b'.shift d = b.shift d ∧ b'.speed d = b.speed d := by
  obtain ⟨hn,hx⟩ := (b.mean_zero_unique hd _ _ (b'.zero d)).mp (b'.isFree hd)
  exact ⟨hn,hx,by rw [Gauge.speed,Gauge.speed,hn,hx]⟩

#print axioms Gauge.unique
#print axioms Gauge.independent

end ADM.Quantum.TorusAtlas
