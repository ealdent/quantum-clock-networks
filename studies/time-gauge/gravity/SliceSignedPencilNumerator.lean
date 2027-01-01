import SliceSignedPencilRows

/-! # No transverse residue at supported maximizers -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Signed
open Endpoint (Mean q halfSq)
variable {Ω : Type} [TopologicalSpace Ω]
variable (p : Pencil Ω)

def Pencil.invLong : C(Ω,ℝ) :=
  ⟨fun ξ => (p.long ξ)⁻¹,p.long.continuous.inv₀ fun ξ => (p.long_pos ξ).ne'⟩

def Pencil.zz₀ : C(Ω,ℝ) := p.trans + p.off^2*p.invLong

def Pencil.zz₁ : C(Ω,ℝ) := -p.trans * (p.band.a+p.band.b) +
  2*p.off*p.slope*p.invLong

def Pencil.zz₂ : C(Ω,ℝ) := p.trans * (p.band.a*p.band.b) +
  p.slope^2*p.invLong

theorem Pencil.zz (t : ℝ) (ξ : Ω) :
    p.zz₀ ξ + p.zz₁ ξ*t + p.zz₂ ξ*t^2 =
      p.trans ξ*p.rad t ξ + (p.line t ξ)^2/p.long ξ := by
  rw [p.line_apply]
  change p.trans ξ + (p.off ξ)^2*(p.long ξ)⁻¹ +
    (-(p.trans ξ) * (p.band.a ξ+p.band.b ξ) +
      ((2:C(Ω,ℝ)) ξ)*p.off ξ*p.slope ξ*(p.long ξ)⁻¹)*t +
    (p.trans ξ * (p.band.a ξ*p.band.b ξ) + (p.slope ξ)^2*(p.long ξ)⁻¹)*t^2 =
      p.trans ξ*q (p.band.a ξ) (p.band.b ξ) t + _ / p.long ξ
  rw [show (2:C(Ω,ℝ)) ξ = 2 by
    rw [← one_add_one_eq_two,ContinuousMap.add_apply,ContinuousMap.one_apply,one_add_one_eq_two],q]
  ring

variable [CompactSpace Ω] (m : Mean Ω)

theorem Pencil.no_pole (hr : p.Regular m) (ξ : Ω) (hξ : ξ ∈ m.support)
    (he : p.band.a ξ = 1) : p.zz₀ ξ + p.zz₁ ξ + p.zz₂ ξ = 0 := by
  have hh := p.zz 1 ξ
  have hq : p.rad 1 ξ = 0 := by
    change (1-p.band.a ξ*1)*(1-p.band.b ξ*1) = 0
    rw [he]; ring
  simpa [p.line_apply,hq,hr.2 ξ hξ he] using hh

omit [CompactSpace Ω] in
theorem Pencil.positive_det (ξ : Ω) : 0 < (p.long * p.weight) ξ :=
  mul_pos (p.long_pos ξ) (p.weight_pos ξ)
#print axioms Pencil.zz
#print axioms Pencil.no_pole
#print axioms Pencil.positive_det

end Signed

end ADM.Slice
