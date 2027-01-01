import GowdyVolumeUVOdeBase

/-! # Transport of arbitrary complex columns

The second column follows from the conjugate solution with its
determinant phase restored. Both the Hermitian form of signature
(1,−1) and the exact composition law hold for all real endpoints.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set MeasureTheory
open Weyl (phase)
open Complex (I)
open scoped Topology Interval ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def transport (w a b : ℝ) (x : ℂ × ℂ) : ℂ × ℂ :=
  ((solve w a).u b * x.1 + turn w a b * conj ((solve w a).v b) * x.2,
   (solve w a).v b * x.1 + turn w a b * conj ((solve w a).u b) * x.2)

theorem transport_evolves (w a : ℝ) (x : ℂ × ℂ) :
    Evolves w (fun b => (transport w a b x).1) (fun b => (transport w a b x).2) :=
  (solve w a).evolves.mix ((solve w a).evolves.mirror a) x.1 x.2

theorem transport_self (w a : ℝ) (x : ℂ × ℂ) : transport w a a x = x := by
  simp [transport,Pair.u_init,Pair.v_init,turn_self]

theorem transport_first (w a b : ℝ) :
    transport w a b (1,0) = ((solve w a).u b,(solve w a).v b) := by
  simp [transport]

theorem Evolves.transport_eq {w : ℝ} {u v : ℝ → ℂ} (h : Evolves w u v) (a b : ℝ) :
    transport w a b (u a,v a) = (u b,v b) := by
  have he := (solve w a).expand h b
  exact Prod.ext he.1.symm he.2.symm

theorem transport_comp (w a b c : ℝ) (x : ℂ × ℂ) :
    transport w b c (transport w a b x) = transport w a c x :=
  (transport_evolves w a x).transport_eq b c

theorem transport_rev (w a b : ℝ) (x : ℂ × ℂ) :
    transport w b a (transport w a b x) = x := by rw [transport_comp,transport_self]

theorem transport_pairing (w a b : ℝ) (x y : ℂ × ℂ) :
    conj (transport w a b x).1 * (transport w a b y).1 -
      conj (transport w a b x).2 * (transport w a b y).2 =
      conj x.1 * y.1 - conj x.2 * y.2 := by
  simpa only [transport_self] using
    (transport_evolves w a x).pairing (transport_evolves w a y) a b

theorem transport_wedge (w a b : ℝ) (x y : ℂ × ℂ) :
    (transport w a b x).1 * (transport w a b y).2 -
      (transport w a b x).2 * (transport w a b y).1 =
      turn w a b * (x.1 * y.2 - x.2 * y.1) := by
  simpa only [transport_self] using
    (transport_evolves w a x).wedge (transport_evolves w a y) a b

theorem turn_continuous : Continuous (fun z : ℝ × ℝ × ℝ => turn z.1 z.2.1 z.2.2) :=
  Weyl.phase_cont.comp (by fun_prop :
    Continuous (fun z : ℝ × ℝ × ℝ => z.1 * (Real.exp z.2.1 - Real.exp z.2.2)))

theorem transport_continuous :
    Continuous (fun z : (ℝ × ℝ × ℝ) × (ℂ × ℂ) => transport z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  have hu := solve_continuous.fst.comp
    (continuous_fst (X:=ℝ × ℝ × ℝ) (Y:=ℂ × ℂ))
  have hv := solve_continuous.snd.comp
    (continuous_fst (X:=ℝ × ℝ × ℝ) (Y:=ℂ × ℂ))
  have ht := turn_continuous.comp
    (continuous_fst (X:=ℝ × ℝ × ℝ) (Y:=ℂ × ℂ))
  exact ((hu.mul continuous_snd.fst).add ((ht.mul hv.star).mul continuous_snd.snd)).prodMk
    ((hv.mul continuous_snd.fst).add ((ht.mul hu.star).mul continuous_snd.snd))

def transportEquiv (w a b : ℝ) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) where
  toFun := transport w a b
  invFun := transport w b a
  left_inv := transport_rev w a b
  right_inv := transport_rev w b a
  map_add' x y := by ext1 <;> simp only [transport,Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' r x := by
    ext1 <;> simp only [transport,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_eq_mul] <;> ring
  continuous_toFun := transport_continuous.comp (by fun_prop : Continuous (fun x : ℂ × ℂ => ((w,a,b),x)))
  continuous_invFun := transport_continuous.comp (by fun_prop : Continuous (fun x : ℂ × ℂ => ((w,b,a),x)))

theorem transportEquiv_apply (w a b : ℝ) (x : ℂ × ℂ) :
    transportEquiv w a b x = transport w a b x := rfl

theorem transportEquiv_symm (w a b : ℝ) :
    (transportEquiv w a b).symm = transportEquiv w b a := rfl

#print axioms transport
#print axioms transport_evolves
#print axioms transport_self
#print axioms transport_first
#print axioms Evolves.transport_eq
#print axioms transport_comp
#print axioms transport_rev
#print axioms transport_pairing
#print axioms transport_wedge
#print axioms turn_continuous
#print axioms transport_continuous
#print axioms transportEquiv
#print axioms transportEquiv_apply
#print axioms transportEquiv_symm

end ADM.Gowdy.VolumeUV
