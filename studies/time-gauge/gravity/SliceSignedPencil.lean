import SliceSignedOperatorBase
import SliceSignedRational
import SliceSignedTauber

/-! # The two-direction determinant along a normalized line -/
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

/-- Along a normalized line the three inverse metric rows are A/Q,
B/Q and C+B²/(AQ). The last residual C is strictly positive. -/
structure Pencil (Ω : Type) [TopologicalSpace Ω] where
  band : Band Ω
  pos : ∀ ξ, 0 < band.b ξ
  cap : ∀ ξ, band.a ξ ≤ 1
  off : C(Ω,ℝ)
  slope : C(Ω,ℝ)
  trans : C(Ω,ℝ)
  good : ∀ ξ, 0 < trans ξ

variable (p : Pencil Ω)

def Pencil.long : C(Ω,ℝ) := p.band.r^2 * p.band.widthSq

theorem Pencil.long_apply (ξ : Ω) :
    p.long ξ = (p.band.r ξ)^2 * halfSq (p.band.a ξ) (p.band.b ξ) := rfl

theorem Pencil.long_pos (ξ : Ω) : 0 < p.long ξ :=
  mul_pos (sq_pos_of_ne_zero (p.band.ne ξ)) (p.band.width_pos ξ)

def Pencil.line (t : ℝ) : C(Ω,ℝ) := p.off + t • p.slope

theorem Pencil.line_apply (t : ℝ) (ξ : Ω) :
    p.line t ξ = p.off ξ + p.slope ξ * t := by
  simp [Pencil.line,mul_comm]

def Pencil.rad (t : ℝ) : C(Ω,ℝ) :=
  ⟨fun ξ => q (p.band.a ξ) (p.band.b ξ) t,by unfold q; fun_prop⟩

theorem Pencil.rad_pos {t : ℝ} (ht : |t| < 1) (ξ : Ω) : 0 < p.rad t ξ := by
  obtain ⟨h,g⟩ := Endpoint.Series.factors (p.pos ξ) (p.band.gap ξ)
    ((mul_le_of_le_one_right (abs_nonneg t) (p.cap ξ)).trans_lt ht)
  exact mul_pos (sub_pos.mpr (abs_lt.mp h).2) (sub_pos.mpr (abs_lt.mp g).2)

def Pencil.weight : C(Ω,ℝ) :=
  ⟨fun ξ => p.trans ξ / (p.band.r ξ)^2,
    p.trans.continuous.div (p.band.r.continuous.pow 2) (fun ξ => pow_ne_zero _ (p.band.ne ξ))⟩

theorem Pencil.weight_pos (ξ : Ω) : 0 < p.weight ξ :=
  div_pos (p.good ξ) (sq_pos_of_ne_zero (p.band.ne ξ))

structure Pencil.Rows (t : ℝ) (G X Y Z T : C(Ω,ℝ)) : Prop where
  speed : p.band.Rows t (p.band.root t) G X
  xx : ∀ ξ, X ξ = p.long ξ / p.rad t ξ
  xy : ∀ ξ, Y ξ = p.line t ξ / p.rad t ξ
  yy : ∀ ξ, Z ξ = p.trans ξ + (p.line t ξ)^2/(p.long ξ*p.rad t ξ)
  det : ∀ ξ, T ξ = p.long ξ*p.weight ξ / (p.rad t ξ)^2

variable [CompactSpace Ω]

def Pencil.Regular (m : Mean Ω) : Prop :=
  Peak m p.band.a ∧ ∀ ξ ∈ m.support, p.band.a ξ = 1 → p.off ξ+p.slope ξ = 0

def Pencil.Equations (m : Mean Ω) (t : ℝ) (G X Y Z T : C(Ω,ℝ)) : Prop :=
  m.avg (p.band.root t) * m.avg G = m.avg X ∧
  (m.avg (p.band.root t))^2 * m.avg T = m.avg X * m.avg Z - (m.avg Y)^2

def Pencil.Law (m : Mean Ω) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), ∃ G X Y Z T : C(Ω,ℝ),
    p.Rows t G X Y Z T ∧ p.Equations m t G X Y Z T
#print axioms Pencil.long_apply
#print axioms Pencil.long_pos
#print axioms Pencil.line_apply
#print axioms Pencil.rad_pos
#print axioms Pencil.weight_pos

end Signed

end ADM.Slice
