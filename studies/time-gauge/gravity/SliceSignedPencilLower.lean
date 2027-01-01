import SliceSignedPencilFloor

/-! # Lower bound at the fastest admissible tilt -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Signed
open Endpoint (Mean q halfSq)
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable (p : Pencil Ω)

def Pencil.OpenLaw (m : Mean Ω) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∃ G X Y Z T : C(Ω,ℝ),
    p.Rows t G X Y Z T ∧ p.Equations m t G X Y Z T

theorem Pencil.lower (m : Mean Ω) (h : p.OpenLaw m) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → t < 1 →
      c*(1-t) ≤ (m.avg (p.band.root t))^2 := by
  obtain ⟨D,hd,hD⟩ := p.uniform_gain
  obtain ⟨ξ₀,h₀⟩ := m.nonempty
  have hc : 0 < m.avg p.trans :=
    m.strict (fun ξ => (p.good ξ).le) h₀ (p.good ξ₀)
  refine ⟨m.avg p.trans/D,div_pos hc hd,?_⟩
  intro t ht h1
  obtain ⟨G,X,Y,Z,T,hr,_,he⟩ := h t ht h1
  have hab : |t| < 1 := by rwa [abs_of_pos ht]
  have hx : ∀ ξ, 0 < X ξ := fun ξ => by
    rw [hr.xx]
    exact div_pos (p.long_pos ξ) (p.rad_pos hab ξ)
  have hX : 0 < m.avg X := m.strict (fun ξ => (hx ξ).le) h₀ (hx ξ₀)
  have hT : (1-t)*m.avg T ≤ D*m.avg X := by
    have hh : m.avg ((1-t) • T) ≤ m.avg (D • X) := by
      apply m.mono
      intro ξ
      rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul]
      apply Pencil.lower_aux ht h1 (p.cap ξ) (p.pos ξ)
        ((p.band.gap ξ).trans_le (p.cap ξ)) (hx ξ) (Q:=p.rad t ξ) rfl _ hd (hD ξ)
      rw [hr.det,hr.xx]
      have hh := p.rad_pos hab ξ
      field_simp
    simpa only [map_smul,smul_eq_mul] using hh
  have hp := p.transverse m hab hr
  rw [← he] at hp
  rw [div_mul_eq_mul_div,div_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ hX
  calc
    _ = (1-t)*(m.avg X*m.avg p.trans) := by ring
    _ ≤ (1-t)*((m.avg (p.band.root t))^2*m.avg T) :=
      mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h1.le)
    _ = (m.avg (p.band.root t))^2*((1-t)*m.avg T) := by ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hT (sq_nonneg (m.avg (p.band.root t))) using 1
      ring

#print axioms Pencil.lower

end Signed

end ADM.Slice
