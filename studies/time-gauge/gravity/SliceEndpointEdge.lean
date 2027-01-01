import SliceEndpointGap
import SliceEndpointBump
import SliceEndpointBootstrap

/-! # The local identity forces a single upper characteristic on the entire support -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable (m : Mean Ω) (p : Band Ω)


theorem Mean.unbounded (hp : p.Positive) {ξ : Ω} (hξ : ξ ∈ m.support)
    {x : ℝ} (hx : 0 < x) (ht : 1 < x * p.a ξ) (B : ℝ) :
    ∃ n : ℕ, B < m.avg (p.G n) * x^n := by
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between ht
  have hμ := m.strict (p.mass_nn x ρ) hξ (p.mass_pos hρ')
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B / m.avg (p.mass x ρ)) hρ
  refine ⟨n,((div_lt_iff₀ hμ).mp hn).trans_le ?_⟩
  have hu := m.mono (f:=ρ^n • p.mass x ρ) (g:=x^n • p.G n)
    (p.cap hp hx.le (zero_le_one.trans hρ.le) n)
  simpa only [map_smul,smul_eq_mul,mul_comm] using hu

theorem Mean.edge (hp : p.Positive) (hl : p.Law m.avg)
    {ξ : Ω} (hξ : ξ ∈ m.support) (hx : ∀ η ∈ m.support, p.a η ≤ p.a ξ)
    {η : Ω} (hη : η ∈ m.support) : p.a η = p.a ξ := by
  have ha := (hp ξ).trans (p.gap ξ)
  let R := (p.a ξ)⁻¹
  have hr : 0 < R := inv_pos.mpr ha
  have hM : R * p.a ξ = 1 := inv_mul_cancel₀ ha.ne'
  have hR (ζ) (hζ : ζ ∈ m.support) : R * p.a ζ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hx ζ hζ) hr.le).trans_eq hM
  by_contra hn
  have hlt := (mul_lt_mul_of_pos_left ((hx η hη).lt_of_ne hn) hr).trans_eq hM
  obtain ⟨x,hx',B,hB⟩ := bootstrap hr (m.loss_nonneg p hp) (m.coeff_nonneg p hp)
    (m.loss_zero p) (m.relation p) (m.recurrence p hp hl) (m.coeff_small p hp)
    ⟨m.avg (p.root R),m.gap_pos p hη hr hlt,m.partial p hp hr hR⟩
  have hu : 1 < x * p.a ξ := hM.symm.trans_lt (mul_lt_mul_of_pos_right hx' ha)
  obtain ⟨n,hn'⟩ := m.unbounded p hp hξ (hr.trans hx') hu B
  exact hn'.not_ge (hB n)
#print axioms Mean.unbounded
#print axioms Mean.edge

end Endpoint

end ADM.Slice
