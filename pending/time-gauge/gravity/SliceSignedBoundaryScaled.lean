import SliceSignedBoundarySupport

/-! # Removing the radial singularity after endpoint saturation -/
noncomputable section
namespace ADM.Slice.Signed.Band
open Filter Set
open Endpoint (Mean q halfSq)
open scoped Topology
set_option maxHeartbeats 1100000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]

namespace Boundary

/-- Normalized rows with a continuous extension up to the endpoint. -/
structure Scaled (p : Band Ω) where
  F : C(ℝ,C(Ω,ℝ))
  G : C(ℝ,C(Ω,ℝ))
  first : ∀ t ≤ 1, ∀ ξ, F t ξ = p.r ξ * Real.sqrt (1-p.b ξ*t)
  second : ∀ t ≤ 1, ∀ ξ,
    G t ξ = p.r ξ * (halfSq 1 (p.b ξ) / (Real.sqrt (1-p.b ξ*t))^3)

variable (p : Band Ω) (m : Mean Ω) (pk : Peak m p.a)

def scaled (hb : ∀ ξ, 0 < p.b ξ) : Scaled p := by
  let B := fun u : ℝ × Ω => 1-p.b u.2*min u.1 1
  have hc : Continuous B := by unfold B; fun_prop
  have hp : ∀ u, 0 < B u := fun u => sub_pos.mpr
    ((mul_le_of_le_one_right (hb u.2).le (min_le_right u.1 1)).trans_lt
      ((p.gap u.2).trans_le (pk.le u.2)))
  have hr : Continuous (fun u : ℝ × Ω => p.r u.2) := p.r.continuous.comp continuous_snd
  have hs : Continuous (fun u : ℝ × Ω => halfSq 1 (p.b u.2)) := by
    unfold halfSq
    fun_prop
  let F : C(ℝ × Ω,ℝ) := ⟨fun u => p.r u.2 * Real.sqrt (B u),hr.mul hc.sqrt⟩
  let G : C(ℝ × Ω,ℝ) := ⟨fun u =>
    p.r u.2 * (halfSq 1 (p.b u.2) / (Real.sqrt (B u))^3),
    hr.mul (hs.div (hc.sqrt.pow 3) (fun u => pow_ne_zero _ (Real.sqrt_pos.mpr (hp u)).ne'))⟩
  refine ⟨F.curry,G.curry,?_,?_⟩
  · intro t ht ξ
    simp [F,B,min_eq_left ht]
  · intro t ht ξ
    simp [G,B,min_eq_left ht]

variable {p m}

namespace Scaled
variable (s : Scaled p)

private theorem normalized {r b t : ℝ} (ht : t < 1) (hv : 0 < 1-b*t) :
    let D := Real.sqrt (1-t)
    let X := r*Real.sqrt (q 1 b t)
    let Y := r*(halfSq 1 b/(Real.sqrt (q 1 b t))^3)
    let Z := r^2*(halfSq 1 b/q 1 b t)
    let F := r * Real.sqrt (1-b*t)
    let G := r * (halfSq 1 b / (Real.sqrt (1-b*t))^3)
    X = D*F ∧ G = D^3*Y ∧ F*G = (1-t)*Z := by
  simp only [q,one_mul]
  have hd := sub_pos.mpr ht
  have hr := Real.sqrt_pos.mpr hd
  have hs := Real.sqrt_pos.mpr hv
  rw [Real.sqrt_mul hd.le]
  refine ⟨by ring,?_,?_⟩
  · rw [mul_pow]
    field_simp
  · field_simp
    rw [Real.sq_sqrt hv.le]

include s in
theorem scaled_law (pk : Peak m p.a) (hb : ∀ ξ, 0 < p.b ξ)
    (ha : ∀ ξ ∈ m.support, p.a ξ = 1) {t : ℝ} (ht : t < 1)
    {Y Z : C(Ω,ℝ)} (hr : p.Rows t (p.root t) Y Z)
    (he : m.avg (p.root t)*m.avg Y = m.avg Z) :
    m.avg (s.F t) * m.avg (s.G t) = m.avg (s.F t * s.G t) := by
  have hu (ξ : Ω) (hξ : ξ ∈ m.support) :
      p.root t ξ = Real.sqrt (1-t) * s.F t ξ ∧
      s.G t ξ = (Real.sqrt (1-t))^3 * Y ξ ∧
      s.F t ξ * s.G t ξ = (1-t)*Z ξ := by
    have hv : 0 < 1-p.b ξ*t := sub_pos.mpr
      ((mul_le_of_le_one_right (hb ξ).le ht.le).trans_lt ((p.gap ξ).trans_le (pk.le ξ)))
    rw [hr.1,hr.2.1,hr.2.2,ha ξ hξ,s.first _ ht.le,s.second _ ht.le]
    exact normalized ht hv
  have hx : m.avg (p.root t) = m.avg (Real.sqrt (1-t) • s.F t) :=
    m.congr fun ξ hξ => (hu ξ hξ).1
  have hy : m.avg (s.G t) = m.avg ((Real.sqrt (1-t))^3 • Y) :=
    m.congr fun ξ hξ => (hu ξ hξ).2.1
  have hz : m.avg (s.F t*s.G t) = m.avg ((1-t) • Z) :=
    m.congr fun ξ hξ => (hu ξ hξ).2.2
  rw [hy,hz,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← he,hx,map_smul,smul_eq_mul,
    pow_succ,Real.sq_sqrt (sub_nonneg.mpr ht.le)]
  ring

include s in
theorem endpoint_law (pk : Peak m p.a) (hb : ∀ ξ, 0 < p.b ξ)
    (ha : ∀ ξ ∈ m.support, p.a ξ = 1)
    (hrad : ∀ t : ℝ, 0 < t → t < 1 → ∃ Y Z, p.Rows t (p.root t) Y Z ∧
      m.avg (p.root t)*m.avg Y = m.avg Z) :
    m.avg (s.F 1) * m.avg (s.G 1) = m.avg (s.F 1 * s.G 1) := by
  have h₁ : Continuous (fun t => m.avg (s.F t) * m.avg (s.G t)) :=
    (m.avg.continuous.comp s.F.continuous).mul (m.avg.continuous.comp s.G.continuous)
  have h₂ : Continuous (fun t => m.avg (s.F t * s.G t)) :=
    m.avg.continuous.comp (s.F.continuous.mul s.G.continuous)
  refine tendsto_nhds_unique_of_eventuallyEq
    (h₁.continuousWithinAt (s:=Iio 1) (x:=1)) (h₂.continuousWithinAt (s:=Iio 1) (x:=1)) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 from zero_lt_one)] with t ht
  obtain ⟨Y,Z,hr,he⟩ := hrad t ht.1 ht.2
  exact s.scaled_law pk hb ha ht.2 hr he

include s in
theorem endpoint_second (pk : Peak m p.a) : s.G 1 = (1/4:ℝ) • s.F 1 := by
  ext ξ
  rw [s.second _ le_rfl,ContinuousMap.smul_apply,s.first _ le_rfl,smul_eq_mul,mul_one]
  have hp : 0 < 1-p.b ξ := sub_pos.mpr ((p.gap ξ).trans_le (pk.le ξ))
  have hq := Real.sqrt_pos.mpr hp
  have he : halfSq 1 (p.b ξ) = Real.sqrt (1-p.b ξ)^4/4 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hp.le]
    unfold halfSq
    ring
  rw [he]
  field_simp

include s in
theorem endpoint_const (pk : Peak m p.a) (hb : ∀ ξ, 0 < p.b ξ)
    (ha : ∀ ξ ∈ m.support, p.a ξ = 1)
    (hrad : ∀ t : ℝ, 0 < t → t < 1 → ∃ Y Z, p.Rows t (p.root t) Y Z ∧
      m.avg (p.root t)*m.avg Y = m.avg Z) :
    ∀ ξ ∈ m.support, s.F 1 ξ = m.avg (s.F 1) := by
  have he := s.endpoint_law pk hb ha hrad
  rw [s.endpoint_second pk,mul_smul_comm,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,← sq] at he
  have hh : (m.avg (s.F 1))^2 = m.avg ((s.F 1)^2) := by linarith only [he]
  exact fun _ hξ => constant_of_eq m hh hξ

end Scaled
end Boundary
#print axioms Boundary.Scaled.scaled_law
#print axioms Boundary.Scaled.endpoint_const
end ADM.Slice.Signed.Band
