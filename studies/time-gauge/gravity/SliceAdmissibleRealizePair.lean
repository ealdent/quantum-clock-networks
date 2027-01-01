import SliceAdmissibleRealizeBase

/-! # Periodic two-site closure on unrestricted Hilbert-valued packet probes -/
noncomputable section
namespace ADM.Slice.LocalAction.Realize

open Filter Set Pair MeasureTheory Direct
open ContinuousMeter (Readout Admissible Along SmoothFamily)
open ContinuousMeter.Realization.Integral
open Sample.Binary (site)
open Endpoint.TwoSite (Pulses probe periodic)
open scoped Topology ContDiff Classical
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000


variable {b : Bundle} {x y : X} {A : Surface} {P Q : X → ℝ}

theorem good_two (ha : Endpoint.TwoSite.Fits (frames b) x y A) :
    Good b.patch {x,y} A := by
  intro p hp
  have hf : Endpoint.TwoSite.FitsAt (frames b) p A := by
    rcases (show p = x ∨ p = y by simpa using hp) with rfl | rfl
    · exact ha.1
    · exact ha.2
  exact (hf.germ (smooth b)).mono fun _ hh => ⟨hh.1,fun r hr => hh.2 ⟨r,hr⟩⟩

/-- A single symbolic tensor realizes the product probe, even for an
arbitrary square-integrable fiber vector. -/
theorem product_mem (b : Bundle) (x y : X) (A : Surface)
    (μ ν : V →L[ℝ] ℝ) (v : Shift.H) : probe x y A μ ν v ∈ full b {x,y} := by
  let ht := ((Symbolic.const b {x,y} 1).coordinate A (x:=y) (by simp) ν).coordinate
    A (x:=x) (by simp) μ
  let z : ↥(bundleCore b {x,y}).D := ⟨ht.tensor v,ht.in_core v⟩
  refine ⟨z,?_⟩
  funext B
  apply Lp.ext
  filter_upwards [(bundleCore b {x,y}).rep_ae z B,
    Lp.coeFn_smul (μ (B x - A x) * ν (B y - A y)) v] with r hr he
  change ((bundleCore b {x,y}).rep z).val B r =
    ((μ (B x - A x) * ν (B y - A y)) • v) r
  rw [hr,he,Pi.smul_apply]
  change v r * (reading A x μ B • reading A y ν B • (1:ℂ)) = _
  rw [smul_smul,reading,reading,map_sub,map_sub,← Complex.coe_smul,smul_eq_mul,mul_one,
    mul_comm,← Complex.coe_smul,smul_eq_mul]

variable (b : Bundle) (U : Set Surface) (h : ℝ)

theorem rule (x y : X) (hp : ContDiff ℝ ∞ P) :
    Rule U (frames b) (instrument b) x y
      (Direct.gen b h (regular {x,y} hp) (regular_zero {x,y}))
      (-Complex.I * (h:ℂ)) (fun ξ => deform (frames b ξ) P 0) := by
  refine ⟨0,?_⟩
  intro Ψ A _ ha p v hd
  rw [Pi.zero_apply,ContinuousLinearMap.zero_apply,add_zero]
  exact gen_along h (regular {x,y} hp) (regular_zero {x,y}) Ψ (good_two ha) hd

/-- The bracket action is the actual raised generator on the same space. -/
theorem closure (x y : X) (hp : ContDiff ℝ ∞ P) (hq : ContDiff ℝ ∞ Q) :
    Closure U (frames b) (instrument b) h x y P Q (full b {x,y})
      (Direct.gen b h (regular {x,y} hp) (regular_zero {x,y}))
      (Direct.gen b h (regular {x,y} hq) (regular_zero {x,y})) where
  products A _ _ := product_mem b x y A
  first := rule b U h x y hp
  second := rule b U h x y hq
  bracket := by
    rw [Direct.hypersurface]
    refine ⟨0,?_⟩
    intro Ψ A _ ha p v hd
    rw [Pi.zero_apply,ContinuousLinearMap.zero_apply,add_zero]
    exact raised_along h (regular {x,y} hp) (regular_zero {x,y})
      (regular {x,y} hq) (regular_zero {x,y}) Ψ (good_two ha) hd

theorem paired : Paired U (frames b) (instrument b) h := by
  intro y hy
  obtain ⟨P,Q,hPQ,hP,hQ⟩ := Endpoint.TwoSite.pulses_exist hy
  exact ⟨P,Q,_,_,_,hPQ,hP,hQ,closure b U h 0 y hPQ.smooth₁ hPQ.smooth₂⟩

#print axioms good_two
#print axioms product_mem
#print axioms rule
#print axioms closure
#print axioms paired

end ADM.Slice.LocalAction.Realize
