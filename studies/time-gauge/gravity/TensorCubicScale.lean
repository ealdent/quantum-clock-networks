import TensorCubicTrials

/-! # The exact change of clock scale that leaves the free probes invariant -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

namespace Readout
open Binary
open scoped ComplexConjugate

namespace Scale
variable {d u v : ℝ} {p : ℝ → ℂ}

structure Map (c d : ℝ) where
  a : ℝ
  b : ℝ
  positive : 0 < a
  rate : hubble d * a = hubble c
  initial : size d b = a

namespace Map
variable (L : Map c d)

def atTime (r : ℝ) := L.a*r+L.b

theorem transport (r : ℝ) : size d (L.atTime r) = L.a * size c r := by
  rw [atTime,size,mul_add,← mul_assoc,L.rate,Real.exp_add,mul_comm]
  exact congrArg (fun y => y * Real.exp (hubble c*r)) L.initial

theorem equal_rate (r : ℝ) : DeSitter.rate d (L.atTime r) = DeSitter.rate c r := by
  rw [DeSitter.rate,DeSitter.rate,L.transport,← mul_assoc,L.rate]

theorem same_point (r : ℝ) : path d (L.atTime r) = path c r := by
  rw [path,path,point,point,← Complex.ofReal_mul,← Complex.ofReal_mul,L.transport,← mul_assoc,L.rate]

theorem same_frame (e : Catalog) (hc : c ≠ 0) (hd : d ≠ 0) (r : ℝ) :
    onFixed e d (L.atTime r) = onFixed e c r := by
  rw [← at_rate e (L.atTime r) hd,L.equal_rate,at_rate e r hc]

theorem unique (hc : c ≠ 0) (r : ℝ) (h : DeSitter.rate d r = DeSitter.rate c t) :
    L.atTime t = r := by
  have hm : hubble d ≠ 0 := by
    intro he
    exact (Complex.ofReal_ne_zero.mp (rate_ne hc)) (by rw [← L.rate,he,zero_mul])
  have q := (L.equal_rate t).trans h.symm
  unfold DeSitter.rate size at q
  exact mul_left_cancel₀ hm (Real.exp_injective (mul_left_cancel₀ hm q))

theorem rigid (he : L.a = 1) (hc : c ≠ 0) : c = d ∧ ∀ r, L.atTime r = r := by
  have e := L.rate
  rw [he,mul_one] at e
  have cd : c = d := by unfold hubble at e; linarith
  have v := L.initial
  rw [he,size,e,Real.exp_eq_one_iff] at v
  have hb := (mul_eq_zero.mp v).resolve_left (Complex.ofReal_ne_zero.mp (rate_ne hc))
  exact ⟨cd,fun r => by rw [atTime,he,hb,one_mul,add_zero]⟩

end Map

theorem align (h : DeSitter.rate d v = DeSitter.rate c t) :
    ∃ L : Map c d, L.atTime t = v := by
  let a := size d v / size c t
  have ha : 0 < a := div_pos (size_pos _ _) (size_pos _ _)
  have h1 : hubble d * a = hubble c := by
    unfold a
    rw [← mul_div_assoc,div_eq_iff (size_pos _ _).ne']
    exact h
  have h2 : size d (v-a*t) = a := by
    rw [size,mul_sub,← mul_assoc (hubble d) a,h1,Real.exp_sub]
    rfl
  exact ⟨⟨a,v-a*t,ha,h1,h2⟩,by change a*t+(v-a*t)=v; ring⟩

#print axioms align
#print axioms Map.transport
#print axioms Map.unique
#print axioms Map.rigid

end Scale

end Readout

end Window

end ADM.Quantum.HJ.TensorCubic
