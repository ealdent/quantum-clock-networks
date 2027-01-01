import TorusSplit
import TorusAtlasProjectOrthogonal

/-! # Countably many gauge and TT tests suffice, without homogeneous shift probes -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Filter
open LatticeLift LatticeReduced
open LatticeChart (Mat Family Cost Mcost)
open LatticeAtlas (Free)
open TorusLapse (Bounded)
open TorusMetric
open TorusModuli.Hamilton (motion)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1050000
variable {s c : ℝ} {d : State} (u : Atlas s c)
open LocalHessian (sine)
open TensorForm (Ray forward_ne)
open LatticeAtlas (atomTT)

/-- The rate pairing after moving derivatives from the shift onto the smooth tensors. -/
theorem split_rate_pair (z : Q) (P D : Tensor R) (M : R) (U : Vec R) :
    avg (pair D (motion z M U P)) =
      avg (pair D (motion z 1 0 P) * M) + avg (dot U (flux (g z).q D)) := by
  have zero : lie chart 0 (g z).q = 0 := by
    funext i j
    simp [lie]
  rw [motion,motion,zero,add_zero,one_smul,pair_add,pair_mul,map_add,flux_smeared,mul_comm M]

private theorem oscillatory_const {a : R}
    (h : ∀ (p : Ray) (b : Fin 2), avg (a * sine p.val (TensorForm.shift b)) = 0) :
    a = avg a • (1:R) := by
  apply sub_eq_zero.mp
  apply Project.scalar_modes
  · rw [mul_one,map_sub,map_smul,avg_one,smul_eq_mul,mul_one,sub_self]
  intro p b
  rw [sub_mul,smul_mul_assoc,one_mul,map_sub,h,map_smul,mean_sine (forward_ne p.property),
    smul_zero,sub_zero]

/-- Testing two quadratures per ray, plus the homogeneous lapse, detects the
    gauge pairing for every lapse and every zero-mean shift. -/
theorem split_gauge_modes {z : Q} {P D : Tensor R}
    (h₀ : avg (pair D (motion z 1 0 P)) = 0)
    (hN : ∀ (p : Ray) (b : Fin 2), avg (pair D (motion z (sine p.val (TensorForm.shift b)) 0 P)) = 0)
    (hU : ∀ (i : I) (p : Ray) (b : Fin 2),
      avg (pair D (motion z 0 (spike i (sine p.val (TensorForm.shift b))) P)) = 0)
    (M : R) (U : Vec R) (hm : ∀ i, avg (U i) = 0) :
    avg (pair D (motion z M U P)) = 0 := by
  have hz : pair D (motion z 1 0 P) = 0 := by
    apply Project.scalar_modes (by rw [mul_one,h₀])
    intro p b
    have e := hN p b
    rw [split_rate_pair] at e
    simpa [dot] using e
  have hu (i : I) : flux (g z).q D i = avg (flux (g z).q D i) • (1:R) := by
    apply oscillatory_const
    intro p b
    have e := hU i p b
    rw [split_rate_pair] at e
    simpa [dot,spike,ite_mul,mul_comm] using e
  rw [split_rate_pair,hz,zero_mul,map_zero,zero_add,dot,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hu i,mul_smul_comm,mul_one,map_smul,hm,smul_zero]

theorem Atlas.separates_modes (hd : Ball s u.t d) {D : Tensor R} (hs : Sym D)
    (hh : ∀ j, avg (pair (TorusModuli.basis j) D) = 0)
    (hw : ∀ i, avg (pair (atomTT i) D) = 0)
    (h₀ : avg (pair D (motion (u.z d) 1 0 (u.W d).P)) = 0)
    (hN : ∀ (p : Ray) (b : Fin 2),
      avg (pair D (motion (u.z d) (sine p.val (TensorForm.shift b)) 0 (u.W d).P)) = 0)
    (hU : ∀ (i : I) (p : Ray) (b : Fin 2),
      avg (pair D (motion (u.z d) 0 (spike i (sine p.val (TensorForm.shift b))) (u.W d).P)) = 0) :
    D = 0 := by
  refine u.separates_mean hd hs ?_ (split_gauge_modes h₀ hN hU)
  intro T ht
  rw [pair_comm]
  exact (Project.cut_iff.mpr ⟨hh,hw⟩) T ht.sym ht.trace ht.div

#print axioms split_rate_pair
#print axioms split_gauge_modes
#print axioms Atlas.separates_modes
end ADM.Quantum.TorusAtlas
