import WickScaleNatural
import TensorCubicGroup

/-!
Transport of the physical Wick matrix, its dense occupation test graph, and
its closure. The comparison unitary changes only the preparation frame.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Flow Flow.DeSitter Flow.DeSitter.Torus
open Filter Set Wick
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
variable {c d s t u v : ℝ} {f p : ℝ → ℂ}
variable (e : Catalog)

def reframe (d v c u : ℝ) : Torus.Unitary e :=
  (onFixed e d v).symm.trans (onFixed e c u)

theorem reframe_apply (z : fixed e) :
    reframe e d v c u (onFixed e d v z) = onFixed e c u z := by
  rw [reframe, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]

theorem reframe_symm : (reframe e d v c u).symm = reframe e c u d v := rfl

theorem reframe_ket (w : Torus.Balanced e) :
    reframe e d v c u (prepared e d v w) = prepared e c u w := reframe_apply e _

theorem reframe_state :
    reframe e d v c u (Torus.state e d v) = Torus.state e c u := reframe_apply e _

theorem reframe_excited (g : Triad) :
    reframe e d v c u (g.excited e d v) = g.excited e c u := reframe_apply e _

theorem reframe_parity (z : fixed e) :
    reframe e d v c u (parity e d v z) = parity e c u (reframe e d v c u z) := by
  let W := reframe e d v c u
  refine congrFun (Continuous.ext_on (Wick.dense e d v)
    (W.continuous.comp (parity e d v).continuous)
    ((parity e c u).continuous.comp W.continuous) ?_) z
  intro x hx
  refine core_induction e d v (P := fun y => W (parity e d v y.val) =
    parity e c u (W y.val)) ⟨x,hx⟩ ?_ ?_ ?_ ?_
  · intro w
    change reframe e d v c u (parity e d v (prepared e d v w)) =
      parity e c u (reframe e d v c u (prepared e d v w))
    rw [parity_prepared, map_smul, reframe_ket, parity_prepared]
  · simp
  · intro a b ha hb
    simp only [Submodule.coe_add, map_add, ha, hb]
  · intro α a ha
    simp only [Submodule.coe_smul_of_tower, map_smul, ha]

variable {e} {B C : Coeffs e} {r : ℝ}

theorem row_scale (hB : Decay e B) (hC : Decay e C)
    (hbc : ∀ g j, C g j = (r:ℂ) * B g j) (w : Occupation.Pattern) :
    row e C w = (r:ℂ) • row e B w := by
  apply (row_sum e C w hC).unique
  apply ((row_sum e B w hB).const_smul (r:ℂ)).congr_fun
  intro g
  simp only [monomial, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
  rw [entry_linear _ _ _ _ _ (C g j), entry_linear _ _ _ _ _ (B g j), hbc, mul_smul]

theorem output_scale (hB : Decay e B) (hC : Decay e C)
    (hbc : ∀ g j, C g j = (r:ℂ) * B g j) (w : Torus.Balanced e) :
    (r:ℂ) • reframe e d v c u (output e d v B hB w) = output e c u C hC w := by
  rw [output, output, reframe_apply, ← map_smul]
  congr 1
  apply Subtype.ext
  exact (row_scale hB hC hbc w.val).symm

theorem core_scale (hB : Decay e B) (hC : Decay e C)
    (hbc : ∀ g j, C g j = (r:ℂ) * B g j) (x : core e d v) :
    (reframe e d v c u x.val, (r:ℂ) • reframe e d v c u (Wick.act e d v B hB x)) ∈
      (Wick.operator e c u C hC).graph := by
  let W := reframe e d v c u
  let G := (Wick.operator e c u C hC).graph
  refine core_induction e d v (P := fun z => (W z.val, (r:ℂ) • W (Wick.act e d v B hB z)) ∈ G)
    x ?_ ?_ ?_ ?_
  · intro w
    change (reframe e d v c u (prepared e d v w),
      (r:ℂ) • reframe e d v c u (Wick.act e d v B hB (Wick.test e d v w))) ∈ G
    rw [reframe_ket, act_test, output_scale hB hC hbc]
    exact operator_test _ _ _ _ _ _
  · simp
    exact G.zero_mem
  · intro a b ha hb
    simp only [Submodule.coe_add, map_add, smul_add]
    exact G.add_mem ha hb
  · intro α a ha
    simp only [Submodule.coe_smul_of_tower, map_smul]
    rw [smul_comm (r:ℂ) α]
    exact G.smul_mem α ha

theorem bare_scale (hB : Decay e B) (hC : Decay e C) (hr : r ≠ 0)
    (hbc : ∀ g j, C g j = (r:ℂ) * B g j) :
    ParityCayley.Identifies (Wick.operator e d v B hB) (parity e d v)
      (Wick.operator e c u C hC) (parity e c u) (reframe e d v c u) r := by
  refine ⟨hr, reframe_parity e, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨z,hz,hv⟩ := (Wick.operator e d v B hB).mem_graph_iff.mp hx
    rw [ParityCayley.transport, ← hz, ← hv]
    exact core_scale hB hC hbc z
  · intro hx
    have hcb (g j) : B g j = ((r⁻¹:ℝ):ℂ) * C g j := by
      rw [hbc, Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr)]
    obtain ⟨z,hz,hv⟩ := (Wick.operator e c u C hC).mem_graph_iff.mp hx
    rw [← ParityCayley.transport_symm (W := reframe e d v c u) hr x]
    rw [ParityCayley.transport, ← hz, ← hv]
    exact core_scale hC hB hcb z

theorem closed_scale (hB : Decay e B) (hC : Decay e C) (hr : r ≠ 0)
    (hb : Hermitian e B) (hc : Hermitian e C) (hbc : ∀ g j, C g j = (r:ℂ) * B g j) :
    ParityCayley.Identifies (closedOp e d v B hB) (parity e d v)
      (closedOp e c u C hC) (parity e c u) (reframe e d v c u) r := by
  have h := bare_scale (d:=d) (v:=v) (c:=c) (u:=u) hB hC hr hbc
  refine ⟨hr, h.parity, fun p => ?_⟩
  rw [closure_graph _ _ _ _ _ hb, closure_graph _ _ _ _ _ hc]
  refine ⟨h.closure p, fun hp => ?_⟩
  have hh := h.symm.closure _ hp
  rwa [ParityCayley.transport_symm hr] at hh

#print axioms reframe_parity
#print axioms closed_scale
end ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
