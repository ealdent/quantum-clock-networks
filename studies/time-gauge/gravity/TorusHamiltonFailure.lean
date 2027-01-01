import TorusHamiltonOmitted
import TorusHamiltonTimelike

/-! # One missing test suffices to exclude an ADM trajectory -/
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

/-- Necessary conditions imposed at a single instant. The observable
is the pairing of shifted momentum with a fixed spatial tensor. -/
def Possible (d : Input S) (A : Tensor R) (N : R) (X : Vec R) : Prop :=
  ∃ (γ : ℝ → Input S) (w : Input S), γ 0 = d ∧ HasDerivAt γ w 0 ∧
    (∀ i j y, HasDerivAt (fun t => eval y (u.q (γ t) i j))
      (eval y (metricRate u d N X i j)) 0) ∧
    HasDerivAt (fun t => avg (pair (u.P (γ t)) A))
      (kick c (u.z d) (u.P d) (u.sym d) N X A) 0

theorem unread {x : Coord T} (ho : ∀ y : Coord S, coordPair (Mix.up h y) x = 0)
    (e : Input S) (b : Input T) : avg (pair (u.P e) (test b x)) = 0 := by
  have he := ho e.2.2
  rw [← field_pair,up_field] at he
  rw [test,pair_rate,map_smul,Chart.P,add_pair,map_add,rate_pair,map_smul,he,smul_zero,
    pair_comm (u.Z e),u.cut e (field_trig x),add_zero,smul_zero]

theorem impossible {p : Coord S} (hu : Inside s u.t ((r,0,p) : Input S))
    (hv : Inside s' v.t (includeData h (r,0,p)))
    {x : Coord T} (ho : ∀ y : Coord S, coordPair (Mix.up h y) x = 0)
    (hf : coordPair (Response.flow v (includeData h (r,0,p))).2.2 x ≠ 0)
    (hn : N ≠ 0) :
    ¬ Possible u (r,0,p) (test (includeData h (r,0,p)) x) N X := by
  rintro ⟨γ,a,h0,hγ,hq,hP⟩
  have hm : metricRate u (r,0,p) N X = u.tangent (r,0,p) a := by
    funext i j
    apply eval_ext
    intro y
    have he := u.metric_derivative hγ (by rw [h0]; exact hu) i j y
    rw [h0] at he
    exact (hq i j y).unique he
  rw [omitted u v h hu hv hm ho] at hP
  simp_rw [unread u h ho] at hP
  exact mul_ne_zero (unfrozen u hu hm hn) hf (hP.unique (hasDerivAt_const _ _))

#print axioms unread
#print axioms impossible

end ADM.Quantum.TorusModuli.Hamilton
