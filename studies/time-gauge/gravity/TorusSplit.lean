import TorusSplitMotion
import TorusSplitDetector

/-! # The TT and ADM gauge tests jointly separate smooth symmetric momenta -/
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

theorem Atlas.split_mean (hd : Ball s u.t d) {A : Tensor R} {b : ℝ}
    (ha : Sym A) (hb : Mcost (fun _ : State => A) b) :
    ∃ T M U, Free T ∧ (∀ i, avg (U i) = 0) ∧ A = T + motion (u.z d) M U (u.W d).P := by
  obtain ⟨f,X,T,_,_,ht,he⟩ := u.split_family (b := b + 1) (by linarith [hb.nonneg])
    (hb.mono (by linarith)) (fun _ => ha)
  exact ⟨_,_,_,ht _,he d hd⟩

theorem Atlas.split_cost (hd : Ball s u.t d) {A : Tensor R} {b : ℝ}
    (ha : Sym A) (hb : Mcost (fun _ : State => A) b) :
    ∃ T M U, Free T ∧ A = T + motion (u.z d) M U (u.W d).P := by
  obtain ⟨T,M,U,ht,_,he⟩ := u.split_mean hd ha hb
  exact ⟨T,M,U,ht,he⟩

theorem Atlas.split_trig (hd : Ball s u.t d) {A : Tensor R} (ha : Sym A) (hf : Fourier A) :
    ∃ T M U, Free T ∧ A = T + motion (u.z d) M U (u.W d).P := by
  obtain ⟨b,_,hb⟩ := LatticeChart.Mcost.fixed (E:=State) hf
  exact u.split_cost hd ha hb

/-- Even the controlled TT families and mean-zero shifts suffice. -/
theorem Atlas.separates_family (hd : Ball s u.t d) {D : Tensor R} (hs : Sym D)
    (ht : ∀ (T : Mat State) (b : ℝ), Mcost T b → (∀ y, Free (T y)) →
      avg (pair D (T (param s u.t (weaken d)))) = 0)
    (hg : ∀ M U, (∀ i, avg (U i) = 0) →
      avg (pair D (motion (u.z d) M U (u.W d).P)) = 0) : D = 0 := by
  apply symmetric_trig_separates hs
  intro A ha hf
  obtain ⟨b,hb,hc⟩ := LatticeChart.Mcost.fixed (E:=State) hf
  obtain ⟨f,X,T,_,hk,ht',he⟩ := u.split_family hb hc (fun _ => ha)
  obtain ⟨hm,hw⟩ := he d hd
  rw [hw,pair_add,map_add,ht T _ hk ht',hg _ _ hm,add_zero]

theorem Atlas.separates_mean (hd : Ball s u.t d) {D : Tensor R} (hs : Sym D)
    (ht : ∀ T, Free T → avg (pair D T) = 0)
    (hg : ∀ M U, (∀ i, avg (U i) = 0) →
      avg (pair D (motion (u.z d) M U (u.W d).P)) = 0) : D = 0 :=
  u.separates_family hd hs (fun _ _ _ h => ht _ (h _)) hg

theorem Atlas.separates (hd : Ball s u.t d) {D : Tensor R} (hs : Sym D)
    (ht : ∀ T, Free T → avg (pair D T) = 0)
    (hg : ∀ M U, avg (pair D (motion (u.z d) M U (u.W d).P)) = 0) : D = 0 :=
  u.separates_mean hd hs ht (fun M U _ => hg M U)

theorem Atlas.identify (hd : Ball s u.t d) {D D' : Tensor R} (hs : Sym D) (hs' : Sym D')
    (ht : ∀ T, Free T → avg (pair D T) = avg (pair D' T))
    (hg : ∀ M U, avg (pair D (motion (u.z d) M U (u.W d).P)) =
      avg (pair D' (motion (u.z d) M U (u.W d).P))) : D = D' := by
  apply sub_eq_zero.mp
  apply u.separates hd
  · intro i j
    rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,hs i j,hs' i j]
  · intro T h
    rw [sub_pair,map_sub,ht T h,sub_self]
  · intro M U
    rw [sub_pair,map_sub,hg M U,sub_self]

#print axioms Atlas.split_cost
#print axioms Atlas.split_trig
#print axioms Atlas.separates_family
#print axioms Atlas.separates
#print axioms Atlas.identify
end ADM.Quantum.TorusAtlas
