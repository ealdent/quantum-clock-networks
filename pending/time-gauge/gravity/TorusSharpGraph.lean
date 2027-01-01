import TorusSharpForce
import TorusSharpDomainBase

/-! # The exact weak force preserves a closed operator graph -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open NormalField (Op)
open Osgood (Detector)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

/-- Simultaneous approximation in the Hilbert norms of the state and its image. -/
def graph (L : Op D) : Submodule ℂ (↥neutral × ↥neutral) :=
  (LinearMap.range (j.prod (j.comp L))).topologicalClosure

theorem graph_coe (L : Op D) :
    (graph L : Set (↥neutral × ↥neutral)) =
      closure (Set.range (fun z : D => (j z,j (L z)))) := rfl

theorem graph_mem (L : Op D) (z : D) : (j z,j (L z)) ∈ graph L :=
  subset_closure (s:=Set.range (fun w : D => (j w,j (L w)))) ⟨z,rfl⟩

theorem graph_closed (L : Op D) : IsClosed (graph L : Set (↥neutral × ↥neutral)) :=
  Submodule.isClosed_topologicalClosure _

variable {L : Op D} {x y y' x' : ↥neutral}

theorem graph_weak (hs : NormalField.Sym j L) (hv : (x,y) ∈ graph L) (z : D) :
    ⟪j (L z),x⟫_ℂ = ⟪j z,y⟫_ℂ :=
  weak_of_mem_closure hs hv z

theorem graph_iff (hs : NormalField.Sym j L) (hm : Maximal L) :
    (x,y) ∈ graph L ↔ ∀ z : D, ⟪j (L z),x⟫_ℂ = ⟪j z,y⟫_ℂ :=
  ⟨graph_weak hs,hm x y⟩

/-- The closure is single-valued already from core symmetry and density. -/
theorem graph_unique (hs : NormalField.Sym j L) (hv : (x,y) ∈ graph L) (hv' : (x,y') ∈ graph L) :
    y = y' := by
  apply ext_inner_left ℂ
  have e : (fun z : ↥neutral => ⟪z,y⟫_ℂ) = (fun z => ⟪z,y'⟫_ℂ) :=
    j_dense.equalizer (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
      (funext fun w => (graph_weak hs hv w).symm.trans (graph_weak hs hv' w))
  exact congrFun e

theorem graph_symmetric (hs : NormalField.Sym j L) (hv : (x,y) ∈ graph L) (hw : (x',y') ∈ graph L) :
    ⟪y,x'⟫_ℂ = ⟪x,y'⟫_ℂ := by
  have hc : IsClosed {v : ↥neutral × ↥neutral | ⟪v.2,x'⟫_ℂ = ⟪v.1,y'⟫_ℂ} :=
    isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  exact closure_minimal (s:=Set.range fun z : D => (j z,j (L z)))
    (by rintro _ ⟨w,rfl⟩; exact graph_weak hs hw w) hc hv

/-- The weak bracket [A,L]=bB, tested only on finite particles, produces
the exact block action on the whole closed graph. -/
theorem graph_linear {A B : ↥neutral →L[ℂ] ↥neutral} {b : ℂ}
    (hs : NormalField.Sym j L) (hm : Maximal L)
    (hw : ∀ x y : D, ⟪j x,A (j (L y))⟫_ℂ - ⟪j (L x),A (j y)⟫_ℂ = b * ⟪j x,B (j y)⟫_ℂ)
    (v : ↥neutral × ↥neutral) (hv : v ∈ graph L) :
    (A v.1,A v.2 - b • B v.1) ∈ graph L := by
  refine (graph_iff hs hm).mpr fun z => ?_
  have hc : IsClosed {p : ↥neutral × ↥neutral |
      ⟪j (L z),A p.1⟫_ℂ = ⟪j z,A p.2 - b • B p.1⟫_ℂ} :=
    isClosed_eq (continuous_const.inner (A.continuous.comp continuous_fst))
      (continuous_const.inner ((A.continuous.comp continuous_snd).sub
        (continuous_const.smul (B.continuous.comp continuous_fst))))
  refine closure_minimal (s:=Set.range fun w : D => (j w,j (L w))) ?_ hc hv
  rintro _ ⟨w,rfl⟩
  change ⟪j (L z),A (j w)⟫_ℂ = ⟪j z,A (j (L w)) - b • B (j w)⟫_ℂ
  rw [inner_sub_right,inner_smul_right,← hw,sub_sub_cancel]

variable {A B : Detector} {b : ℂ}

theorem graph_act (hs : NormalField.Sym j L) (hm : Maximal L)
    (hw : ∀ x y : D, ⟪j x,A.act (j (L y))⟫_ℂ - ⟪j (L x),A.act (j y)⟫_ℂ =
      b * ⟪j x,B.act (j y)⟫_ℂ)
    (v : ↥neutral × ↥neutral) (hv : v ∈ graph L) :
    (A.act v.1,A.act v.2 - b • B.act v.1) ∈ graph L :=
  graph_linear hs hm hw v hv

theorem graph_scaled (hs : NormalField.Sym j L) (hm : Maximal L)
    (hw : ∀ x y : D, ⟪j x,A.act (j (L y))⟫_ℂ - ⟪j (L x),A.act (j y)⟫_ℂ =
      b * ⟪j x,B.act (j y)⟫_ℂ)
    (α : ℂ) (v : ↥neutral × ↥neutral) (hv : v ∈ graph L) :
    (α • A.act v.1,α • A.act v.2 + (-α * b) • B.act v.1) ∈ graph L := by
  have e := (graph L).smul_mem α (graph_act hs hm hw v hv)
  change (α • A.act v.1,α • (A.act v.2 - b • B.act v.1)) ∈ graph L at e
  rw [smul_sub,smul_smul] at e
  rw [neg_mul,neg_smul,← sub_eq_add_neg]
  exact e

variable {i : Fin 5} {h : ℝ}

theorem graph_Q (hm : Maximal (Q i)) (hd : SlotDeriv i Complex.I A B)
    (α : ℂ) (v : ↥neutral × ↥neutral) (hv : v ∈ graph (Q i)) :
    (α • A.act v.1,α • A.act v.2 + (-α * (-Complex.I / 2)) • B.act v.1) ∈ graph (Q i) :=
  graph_scaled (Q_sym i) hm (weak_Q hd) α v hv

theorem graph_P (hm : Maximal (P h i)) (hd : SlotDeriv i 1 A B)
    (α : ℂ) (v : ↥neutral × ↥neutral) (hv : v ∈ graph (P h i)) :
    (α • A.act v.1,α • A.act v.2 + (-α * (Complex.I * (h:ℂ))) • B.act v.1) ∈ graph (P h i) :=
  graph_scaled (P_sym h i) hm (weak_P hd h) α v hv

#print axioms graph_coe
#print axioms graph_mem
#print axioms graph_closed
#print axioms graph_weak
#print axioms graph_iff
#print axioms graph_unique
#print axioms graph_symmetric
#print axioms graph_linear
#print axioms graph_act
#print axioms graph_scaled
#print axioms graph_Q
#print axioms graph_P
end ADM.Quantum.Sharp.Free
