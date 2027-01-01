import TorusMotionLocal
import TorusMotionIdentityTest

/-! # Erasing modes and taking products in a common analytic chart -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open TorusAtlas.Clip (Window)
open TorusModuli (Hom)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {f g₀ : R} {X A B : Tensor R} {V : Vec R}
open TorusAtlas.Local (JointAt)
open TorusAtlas (weaken)
open TorusLapse (Cap)
variable {ε : ℝ} {F : Input → R}

def lowMap : Input →L[ℝ] Input := TorusAtlas.both 0

theorem low_lipschitz (p q : Input) : ‖low p - low q‖ ≤ ‖p-q‖ := by
  change ‖lowMap p - lowMap q‖ ≤ _
  rw [← map_sub]
  change ‖low (p-q)‖ ≤ _
  generalize p - q = y
  simp only [low,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  exact max_le_max le_rfl (max_le_max (le_max_left _ _) (le_max_left _ _))

theorem low_tendsto (s : ℝ) :
    Tendsto low (𝓝 (center s)) (𝓝 (center s)) :=
  lowMap.continuous.tendsto (center s)

theorem _root_.ADM.Quantum.TorusAtlas.Local.JointAt.low (h : JointAt (center s) F) :
    JointAt (center s) (fun d => F (low d)) := by
  intro x
  let A : Input × Point →L[ℝ] Input × Point :=
    (lowMap.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  exact (h x).comp (f:=A) (g:=fun z : Input × Point => eval z.2 (F z.1))
    (x:=(center s,x)) (A.analyticAt _)

theorem joint_sum {ι : Type} [Fintype ι] {f : ι → Input → R}
    (h : ∀ i, JointAt (center s) (f i)) :
    JointAt (center s) (fun d => ∑ i, f i d) := by
  classical
  suffices ∀ t : Finset ι, JointAt (center s) (fun d => ∑ i ∈ t, f i d) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using (JointAt.zero (a:=center s))
  | @insert i t hi ht =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ht

theorem joint_pair {A B : Input → Tensor R}
    (ha : ∀ i j, JointAt (center s) fun d => A d i j)
    (hb : ∀ i j, JointAt (center s) fun d => B d i j) :
    JointAt (center s) (fun d => pair (A d) (B d)) := by
  unfold pair
  exact joint_sum fun i => joint_sum fun j => (ha i j).mul (hb i j)

theorem joint_bend (u : Atlas s c) {P : Input → Tensor R}
    (hp : ∀ i j, JointAt (center s) fun d => P d i j) (i j : I) :
    JointAt (center s) (fun d => TorusMetric.bend (u.core d) (P d) i j) := by
  have hb : JointAt (center s) fun d => both (g (u.core d)).q (P d) i j := by
    unfold both
    exact joint_sum fun k => (joint_q u i k).mul
      (joint_sum fun l => (joint_q u j l).mul (hp k l))
  have hq := joint_pair (A:=fun d => (g (u.core d)).q) (B:=P) (joint_q u) hp
  exact (joint_w u).mul ((hb.scale 2).sub (hq.mul (joint_q u i j)))

#print axioms low_lipschitz
#print axioms low_tendsto
#print axioms JointAt.low
#print axioms joint_sum
#print axioms joint_pair
#print axioms joint_bend

end ADM.Quantum.Motion
