import TorusSpacetimeForce

/-! # Restoring the full normal and shift force on spatially varying data -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

variable {s c : ℝ} {u : Atlas s c} {d : State} {b : Gauge u}
  {γ : ℝ → State} {τ : ℝ}
open TorusMetric Homogeneous

open Wheeler LatticeLift LatticeReduced
open TorusModuli.Hamilton (motion)
open TorusModuli.Hamilton.Force (matJet_of_smooth sym_jet)
open EinsteinKinetic (MatJet)

def leaf (b : Gauge u) (d : State) : Leaf where
  m := g (u.z d)
  w := u.W d
  N := b.N d
  U := reciprocal (b.N d) (fun x => right_ne_zero_of_mul (b.oriented d x).ne)
  X := b.shift d
  unit := mul_reciprocal _ _

def path (b : Gauge u) (γ : ℝ → State) (τ t : ℝ) := leaf b (γ (τ+t))

theorem start (b : Gauge u) (γ : ℝ → State) (τ : ℝ) :
    path b γ τ 0 = leaf b (γ τ) := by rw [path,add_zero]

theorem vacuum (h : ADMAt b γ τ) : (leaf b (γ τ)).Vacuum (3*c^2/16) :=
  ⟨h.vacuum.vanish,h.vacuum.rho,h.vacuum.potential,h.vacuum.energy,h.vacuum.divergence⟩

theorem metric_jet (h : ADMAt b γ τ) :
    MatJet (fun t => u.q (γ (τ+t)))
      (motion (u.z (γ τ)) (b.N (γ τ)) (b.shift (γ τ)) (u.W (γ τ)).P) := by
  refine matJet_of_smooth ?_ ?_
  · intro i j x
    let l := fun y : ℝ × Point => (τ+y.1,y.2)
    have he : ContDiffAt ℝ ∞ (fun y : ℝ × Point => eval y.2 (u.q (γ y.1) i j)) (l (0,x)) := by
      simpa only [l,add_zero] using h.regular.metric i j x
    exact he.comp (0,x) (show ContDiffAt ℝ ∞ l (0,x) by unfold l; fun_prop)
  · intro i j x
    have he := h.metric i j x
    have e : HasDerivAt (fun r => eval x (u.q (γ r) i j))
        (eval x (motion (u.z (γ τ)) (b.N (γ τ)) (b.shift (γ τ)) (u.W (γ τ)).P i j))
        (τ+0) := by simpa only [add_zero] using he
    simpa only [Function.comp_def,mul_one] using e.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add τ)

private theorem unpack_zero {D : Tensor R} (hv : packT D = 0) : D = 0 :=
  congrArg (fun v => (unpack v).1) hv

/-- The weak physical-momentum law determines the complete pointwise
tensor, including the two derivatives of the lapse and density transport. -/
theorem force_eq (h : ADMAt b γ τ) :
    let f := leaf b (γ τ)
    physicalRate b (γ τ) =
      f.N • f.force (constR R (3*c^2/16)) + ADM.momentumRate chart f.X f.w.P := by
  let f := leaf b (γ τ)
  let T := f.N • f.force (constR R (3*c^2/16)) + ADM.momentumRate chart f.X f.w.P
  have he (B : Tensor R) (hb : Sym B) :
      avg (pair (physicalRate b (γ τ)) B) = avg (pair T B) := by
    have ht := h.physical_balance hb
    have he := (pair_jet h.physical_jet (MatJet.const B)).base.average
    simp only [pair_zero,add_zero] at he
    have ht' : HasDerivAt (fun r => avg (pair (u.W (γ r)).P B))
        (avg (pair T B)) (τ+0) := by
      unfold T f
      rw [add_zero,add_pair,map_add,(vacuum h).balance hb]
      exact ht
    have ht'' := ht'.comp (h := fun y => τ+y) 0 ((hasDerivAt_id' (0:ℝ)).const_add τ)
    rw [mul_one] at ht''
    exact he.unique ht''
  let D := physicalRate b (γ τ) - T
  have hs : Sym (physicalRate b (γ τ)) := sym_jet (fun _ => (u.W _).sym) h.physical_jet
  have hs' : Sym T := by
    intro i j
    simp only [T,ADM.momentumRate,Pi.add_apply,Pi.smul_apply,
      f.force_sym _ i j,up_sym chart f.X _ f.w.sym i j,f.w.sym i j]
  have hD : Sym D := fun i j => congrArg₂ (· - ·) (hs i j) (hs' i j)
  have h0 : avg (pair D D) = 0 := by
    change avg (pair (physicalRate b (γ τ) - T) D) = 0
    rw [sub_pair,map_sub,he D hD,sub_self]
  have hv : packT D = 0 := by
    by_contra hne
    exact (LatticeTT.fields_positive hne).ne' ((field_pair D D).trans h0)
  change physicalRate b (γ τ) = T
  exact sub_eq_zero.mp (unpack_zero hv)

#print axioms vacuum
#print axioms force_eq

end ADM.Quantum.TorusAtlas.Spacetime
