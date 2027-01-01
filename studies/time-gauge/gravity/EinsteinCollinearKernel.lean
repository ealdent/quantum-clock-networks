import EinsteinCollinearCross

/-! # Cancellation before the phase average
The inverse-metric term and the two connection corrections have
coefficients 1/2, -1/4, -1/4 on the same tensor contraction. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset LatticeTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

namespace Collinear

theorem pair_swap {A B C : Tensor ℝ} (ha : Sym A) (hb : Sym B) (hc : Sym C) :
    pair A (act B C) = pair A (act C B) := by
  rw [← sym_transpose ha,pair_comm]
  rw [pair_transpose,transpose_act,sym_transpose hb,sym_transpose hc,sym_transpose ha,pair_comm]

theorem pair_jordan {A B C : Tensor ℝ} (ha : Sym A) (hb : Sym B) (hc : Sym C) :
    pair C (jordan A B) = pair A (act B C) := by
  rw [jordan,pair_mul,pair_add,pair_swap hc ha hb,pair_act C B A,sym_transpose hb,pair_comm _ A]
  ring

/-- The ordered density itself vanishes, with no use of a Fourier selection
rule or cancellation between permutations. The undifferentiated slot only
needs to be symmetric and transverse. -/
theorem kernel_zero {v : Vec ℝ} {A B C : Tensor ℝ} (ha : Sym A) (hb : Sym B) (hc : Sym C)
    (na : Normal v A) (nb : Normal v B) (nc : Normal v C) (tb : diag B = 0) (tc : diag C = 0) :
    kernel (1/2) A (symbol v B) (symbol v C) = 0 := by
  change contract (-A) (linear v B) (linear v C) +
    contract delta (second v A B) (linear v C) +
    contract delta (linear v B) (second v A C) = 0
  rw [inverse ha hb hc na nb nc tb,contract_linear (second_sym _ ha hb) hc nc tc,
    linear_contract (second_sym _ ha hc) hb nb tb,second_long na nb,second_long na nc,
    pair_mul,pair_mul,pair_jordan ha hb hc,pair_jordan ha hc hb,pair_swap ha hc hb]
  ring

def direction (p : Lattice) : Vec ℝ := fun i => (p i : ℝ)

def Along (v : Vec ℝ) (p : Lattice) : Prop := ∃ r : ℝ, direction p = r • v

theorem Along.normal {v : Vec ℝ} {p : Lattice} {A : Tensor ℝ} (e : Along v p)
    (hp : p ≠ 0) (ha : TT p A) : Normal v A := by
  obtain ⟨r,hr⟩ := e
  have h : r ≠ 0 := by
    rintro rfl
    apply hp
    funext i
    have hi := congrFun hr i
    simpa [direction] using hi
  intro j
  apply (mul_eq_zero.mp _).resolve_left h
  have t : ∑ i, direction p i * A i j = 0 := ha.2.2 j
  rw [hr] at t
  simpa only [Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc] using t

theorem plane_eq {v : Vec ℝ} {p : Lattice} {r : ℝ} (e : direction p = r • v)
    (A : Tensor ℝ) : plane p A = r • symbol v A := by
  funext i j k
  have t : (p i:ℝ) = r * v i := congrFun e i
  simp only [plane,t,Pi.smul_apply,smul_eq_mul,symbol,mul_assoc]

theorem factor_zero {v : Vec ℝ} {q r : Lattice} {A B C : Tensor ℝ}
    (eq : Along v q) (er : Along v r)
    (ha : Sym A) (hb : Sym B) (hc : Sym C) (na : Normal v A) (nb : Normal v B) (nc : Normal v C)
    (tb : diag B = 0) (tc : diag C = 0) : factor A B C q r = 0 := by
  obtain ⟨s,hs⟩ := eq
  obtain ⟨t,ht⟩ := er
  rw [factor,plane_eq hs,plane_eq ht,kernel_mul₂,kernel_mul₃,
    kernel_zero ha hb hc na nb nc tb tc,mul_zero,mul_zero]

theorem ordered_zero {v : Vec ℝ} {p q r : Lattice} {A B C : Tensor ℝ}
    (ep : Along v p) (eq : Along v q) (er : Along v r)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (ha : TT p A) (hb : TT q B) (hc : TT r C) (a b c : ℝ) :
    ordered (tensor p A a) (tensor q B b) (tensor r C c) = 0 := by
  rw [ordered_mode,factor_zero eq er ha.1 hb.1 hc.1 (ep.normal hp ha) (eq.normal hq hb)
    (er.normal hr hc) hb.2.1 hc.2.1,zero_mul]

theorem vertex_zero {v : Vec ℝ} {p q r : Lattice} {A B C : Tensor ℝ}
    (ep : Along v p) (eq : Along v q) (er : Along v r)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (ha : TT p A) (hb : TT q B) (hc : TT r C) (a b c : ℝ) :
    vertex (tensor p A a) (tensor q B b) (tensor r C c) = 0 := by
  rw [vertex,ordered_zero ep eq er hp hq hr ha hb hc,ordered_zero ep er eq hp hr hq ha hc hb,
    ordered_zero eq ep er hq hp hr hb ha hc,ordered_zero eq er ep hq hr hp hb hc ha,
    ordered_zero er ep eq hr hp hq hc ha hb,ordered_zero er eq ep hr hq hp hc hb ha]
  norm_num

#print axioms kernel_zero
#print axioms factor_zero
#print axioms ordered_zero
#print axioms vertex_zero
end Collinear
end ADM.Quantum.EinsteinVertex
