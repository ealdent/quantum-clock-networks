import GowdyArealFree

/-! # Coupling a free mean to a parameter-dependent radiation propagator -/
noncomputable section
namespace ADM.Gowdy.ArealHilbert
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

open History MeasureTheory ArealFree
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def pair (V : Op E) (t : ℝ) : Op (Kin E) := (lift V).trans (U t)

theorem pair_self {V : Op E} {t : ℝ} (hv : ∀ v, V v = v) (ht : t = 0) (x : Kin E) :
    pair V t x = x := by
  change U t (lift V x) = x
  rw [lift_id V hv,ht,U_zero]

theorem pair_comp {V W T : Op E} {a b c : ℝ} (hv : ∀ v, V (W v) = T v)
    (ht : c = a+b) (x : Kin E) : pair V a (pair W b x) = pair T c x := by
  change U a (lift V (U b (lift W x))) = U c (lift T x)
  rw [← U_lift,lift_comp hv,← U_add,ht]

theorem pair_joint (V : ℝ → ℝ → ℝ → Op E) (t : ℝ → ℝ → ℝ → ℝ)
    (hv : Continuous (fun z : ℝ × ℝ × ℝ × E => V z.1 z.2.1 z.2.2.1 z.2.2.2))
    (ht : Continuous (fun z : ℝ × ℝ × ℝ => t z.1 z.2.1 z.2.2)) :
    Continuous (fun z : ℝ × ℝ × ℝ × Kin E => pair (V z.1 z.2.1 z.2.2.1)
      (t z.1 z.2.1 z.2.2.1) z.2.2.2) := by
  let L := fun p : ℝ × ℝ × ℝ => V p.1 p.2.1 p.2.2
  have hc (x : E) : Continuous (fun p => L p x) :=
    hv.comp (show Continuous (fun p : ℝ × ℝ × ℝ => (p.1,p.2.1,p.2.2,x)) by fun_prop)
  have hp : Continuous (fun z : ℝ × ℝ × ℝ × Kin E => (z.1,z.2.1,z.2.2.1)) := by fun_prop
  have hf : Continuous (fun z : ℝ × ℝ × ℝ × Kin E => z.2.2.2) := by fun_prop
  have res := (U_joint (E := E)).comp ((ht.comp hp).prodMk
    ((lift_joint L hc).comp (hp.prodMk hf)))
  exact res

#print axioms pair_self
#print axioms pair_comp
#print axioms pair_joint

end ADM.Gowdy.ArealHilbert
