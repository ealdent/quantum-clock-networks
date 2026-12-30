import TorusHelixSignal
import TorusSmoothRecompute

/-! # Exact compatibility with cutoffs containing the two polarization sites -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {A B : Tensor R} {x y : R}

open LatticeCharge (Site idx)
open LatticeAtlas (coefficient atom_pack)
open LatticeLift (field_pair)
open Homogeneous (Rate)
variable {S : Finset Site}

def Keeps (S : Finset Site) := ∀ i : Fin 2, (ray,i) ∈ S

theorem keeps_eventually : ∀ᶠ S in atTop, Keeps S := by
  filter_upwards [eventually_ge_atTop ({(ray,0),(ray,1)} : Finset Site)] with S hS
  intro i
  apply hS
  fin_cases i <;> simp

theorem Keeps.preserve (hS : Keeps S) (x : Plane) :
    liftCoord S (projectCoord S (put x)) = put x := by
  have ha : liftCoord S (projectCoord S anisotropy) = anisotropy := by
    refine Prod.ext rfl ?_
    change keep S 0 = 0
    rw [map_zero]
  have he (i k : Fin 2) :
      liftCoord S (projectCoord S (modeUnit (ray,i,k))) = modeUnit (ray,i,k) :=
    lift_project_wave (hS i) k
  simp only [put_apply,oscillation,polarized,map_smul,map_add,map_sum,ha,he]

theorem Keeps.exact (hS : Keeps S) (y : Params) : cutoff S (lift y) = lift y := by
  change (y.1,liftCoord S (projectCoord S (put y.2.1)),
    liftCoord S (projectCoord S (put y.2.2))) = _
  rw [hS.preserve,hS.preserve]; rfl

private theorem retained {v : State} (hd : Ball s u.t d) (h : Rate u d v)
    (hs : cutoff S d = d) : u.flow S (project S d) = project S v := by
  have hm (i : ↥S) (k : Fin 2) :
      (u.flow S (project S d)).2.1.2 i k = coefficient v.2.1.2 (idx i.val k) ∧
      (u.flow S (project S d)).2.2.2 i k = coefficient v.2.2.2 (idx i.val k) := by
    have he := u.retained hd i.val k i.property
    rw [hs] at he
    have hx := h.position.2 (idx i.val k)
    have hp := h.momentum.2 (idx i.val k)
    rw [← field_pair,atom_pack,frame_read] at hx hp
    exact ⟨he.1.trans hx.symm,he.2.trans hp.symm⟩
  have hg (i : Fin 5) := Smooth.retained_shear hd i S
  simp only [hs] at hg
  refine Prod.ext h.scale.symm (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · exact funext fun i => (hg i).1.trans (h.shear i).1.symm
  · exact funext fun i => funext fun k => (hm i k).1
  · exact funext fun i => (hg i).2.trans (h.shear i).2.symm
  · exact funext fun i => funext fun k => (hm i k).2

theorem Trajectory.finite {Y : ℝ → Params} {ε t : ℝ} {y : Params}
    (h : Trajectory u y ε Y) (hS : Keeps S) (ht : t ∈ Ioo (-ε) ε) :
    HasDerivAt (fun r => project S (lift (Y r))) (u.flow S (project S (lift (Y t)))) t := by
  obtain ⟨hd,v,hv,hr⟩ := h.full t ht
  simp only [Function.comp_apply] at hd hr
  rw [retained hd hr (hS.exact (Y t))]
  exact (project S).hasFDerivAt.comp_hasDerivAt t hv

#print axioms Keeps.exact
#print axioms Trajectory.finite

theorem support (y : Params) (i : TensorForm.Index)
    (hi : coefficient (lift y).2.1.2 i ≠ 0) : i.1 = ray := by
  let S : Finset Site := {(ray,0),(ray,1)}
  have hs : Keeps S := by intro j; fin_cases j <;> simp [S]
  have ht : keep S (lift y).2.1.2 = (lift y).2.1.2 :=
    congrArg (fun d : State => d.2.1.2) (hs.exact y)
  by_contra he
  have hn : LatticeAtlas.site i ∉ S := by simp [S,LatticeAtlas.site,he]
  apply hi
  rw [coefficient,← ht,keep_apply,if_neg hn,mul_zero]

theorem Clock.nonzero_mode {p ε t : ℝ} {Y : ℝ → Params} (h : Clock u p ε Y)
    (ht : t ∈ Ioo 0 ε) :
    ∃ a b : Fin 2, coefficient (lift (Y t)).2.1.2 (ray,a,b) ≠ 0 := by
  obtain ⟨⟨k,a,b⟩,hi⟩ := h.wave ht
  have he : k = ray := support _ _ hi
  subst k
  exact ⟨a,b,hi⟩

#print axioms Clock.nonzero_mode

end ADM.Quantum.TorusAtlas.Helix
