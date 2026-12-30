import TorusHamiltonPath

/-! # Evaluate the full ADM momentum equation on an arbitrary fixed metric test -/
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

variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

open Response (metricRate)
variable {w : Input S} {N : R} {X : Vec R}

def kick (c : ℝ) (z : Q) (P : Tensor R) (hp : Sym P) (N : R) (X : Vec R) (A : Tensor R) :=
  -deriv (fun t => generator c N X P hp (region.move z (pack (A,0)) t)) 0

theorem no_matter (d : Input S) : phi (u.z d) = 0 := by
  change phi (u.core d) = 0
  exact u.phi d

theorem physical_line (hd : Inside s u.t d) (x p : Coord S) :
    ∀ᶠ t in 𝓝 (0:ℝ), region.move (u.z d) (pack (test d x,0)) t =
      u.z (line d x p t) := by
  have hs : Sym (test d x) := sym_scale (field_trig x).sym _
  filter_upwards [metric_line u hd x p,move_line (u.z d) (test d x,0) hs] with t ht e
  apply Subtype.ext
  rw [e,← data_eq (u.z d),← data_eq (u.z (line d x p t)),no_matter,no_matter]
  change pack (u.q d,0) + t • pack (test d x,0) = pack (u.q (line d x p t),0)
  rw [← packLinear_apply,← packLinear_apply (test d x,0),← map_smul,← map_add,
    packLinear_apply,ht]
  simp [Prod.mk_add_mk,Prod.smul_mk,test]

theorem actual_force (hd : Inside s u.t d) (hm : metricRate u d N X = u.tangent d w)
    (x : Coord S) :
    kick c (u.z d) (u.P d) (u.sym d) N X (test d x) =
      readingRate d (predicted u X d w.1) x := by
  have he : (fun t => generator c N X (u.P d) (u.sym d)
      (region.move (u.z d) (pack (test d x,0)) t)) =ᶠ[𝓝 0] frozen u d N X x 0 :=
    (physical_line u hd x 0).mono fun t h => congrArg _ h
  rw [kick,he.deriv_eq,(force u hd hm x).deriv,neg_neg]

#print axioms physical_line
#print axioms actual_force

end ADM.Quantum.TorusModuli.Hamilton
