import GowdyCrossRicciBlocks

/-! # Equivalence of vacuum and the two-polarization areal equations

The sixteen components are calculated off shell. At a single point
the second-order equation for γ is retained. On the open domain the
first-order constraints and wave equations imply it by energy balance.
-/
noncomputable section
namespace ADM.Gowdy.Cross
set_option maxHeartbeats 2100000
set_option maxRecDepth 3000

def components (φ ψ γ : Field) (p : ℝ × ℝ) : Four → Four → ℝ :=
  let H := (dt γ p - density φ ψ p) / (2*p.1)
  let M := (dx γ p - current φ ψ p) / (2*p.1)
  let D := (first φ ψ p - secondary φ ψ γ p) / 2
  let Y := -ratioY φ γ p * first φ ψ p / 2 +
    ratioZ φ γ p * (ψ p^2 * first φ ψ p / 2 + ψ p * second φ ψ p)
  let J := ratioZ φ γ p * (ψ p * first φ ψ p + second φ ψ p) / 2
  let Z := ratioZ φ γ p * first φ ψ p / 2
  ![![H+D,M,0,0],![M,H-D,0,0],![0,0,Y,J],![0,0,J,Z]]

variable {φ ψ γ : Field} (hφ : Regular φ) (hψ : Regular ψ) (hγ : Regular γ)
include hφ hψ hγ

theorem Ric_eq (p : ℝ × ℝ) (hp : 0 < p.1) (i j : Four) :
    Ric φ ψ γ i j p = components φ ψ γ p i j := by
  fin_cases i <;> fin_cases j <;>
    simp [components,Ric_00 hφ hψ hγ p hp,Ric_01 hφ hψ hγ p hp,
      Ric_10 hφ hψ hγ p hp,Ric_11 hφ hψ hγ p hp,Ric_22 hφ hψ hγ p hp,
      Ric_23 hφ hψ hγ p hp,Ric_32 hφ hψ hγ p hp,Ric_33 hφ hψ hγ p hp,
      Gowdy.Ric_eq hφ hγ p hp,Gowdy.components]
  all_goals try (rw [Ric_slots hφ hψ hγ p hp]; simp [ricci,Fin.sum_univ_four,slots,partialD])
  all_goals
    simp only [density,current,energy,flux,first,secondary]
    field_simp
    ring

theorem ricci_zero_iff (p : ℝ × ℝ) (hp : 0 < p.1) :
    (∀ i j, Ric φ ψ γ i j p = 0) ↔
      first φ ψ p = 0 ∧ second φ ψ p = 0 ∧ dt γ p = density φ ψ p ∧
        dx γ p = current φ ψ p ∧ secondary φ ψ γ p = 0 := by
  constructor
  · intro h
    have he (i j : Four) : components φ ψ γ p i j = 0 :=
      (Ric_eq hφ hψ hγ p hp i j).symm.trans (h i j)
    have hz : ratioZ φ γ p ≠ 0 := (div_pos (fiberZ_pos φ p) (base_pos φ γ p)).ne'
    have kill (r : ℝ) (hr : ratioZ φ γ p * r / 2 = 0) : r = 0 :=
      (mul_eq_zero.mp ((div_eq_zero_iff.mp hr).resolve_right (by norm_num))).resolve_left hz
    have hf : first φ ψ p = 0 := kill _ (he 3 3)
    have hg := kill (ψ p * first φ ψ p + second φ ψ p) (he 2 3)
    rw [hf,mul_zero,zero_add] at hg
    have h01 : (dx γ p - current φ ψ p) / (2*p.1) = 0 := he 0 1
    have h00 : (dt γ p - density φ ψ p) / (2*p.1) +
        (first φ ψ p - secondary φ ψ γ p) / 2 = 0 := he 0 0
    have h11 : (dt γ p - density φ ψ p) / (2*p.1) -
        (first φ ψ p - secondary φ ψ γ p) / 2 = 0 := he 1 1
    have hsum : (dt γ p - density φ ψ p) / (2*p.1) = 0 := by linarith only [h00,h11]
    have ht : 2 * p.1 ≠ 0 := by positivity
    exact ⟨hf,hg,sub_eq_zero.mp ((div_eq_zero_iff.mp hsum).resolve_right ht),
      sub_eq_zero.mp ((div_eq_zero_iff.mp h01).resolve_right ht),by linarith only [hf,h00,h11]⟩
  · rintro ⟨hf,hg,ht,hx,hs⟩ i j
    rw [Ric_eq hφ hψ hγ p hp]
    fin_cases i <;> fin_cases j <;> simp [components,hf,hg,ht,hx,hs]

theorem vacuum_iff : Vacuum φ ψ γ ↔ Equations φ ψ γ := by
  constructor
  · intro h p hp
    obtain ⟨hf,hg,ht,hx,_⟩ := (ricci_zero_iff hφ hψ hγ p hp).mp (h p hp)
    exact ⟨hf,hg,ht,hx⟩
  · intro h p hp
    obtain ⟨hf,hg,ht,hx⟩ := h p hp
    exact (ricci_zero_iff hφ hψ hγ p hp).mpr
      ⟨hf,hg,ht,hx,h.secondary_eq hφ hψ p hp⟩

omit hφ hψ hγ in
theorem vacuum_iff_C2 (hf : Smooth2 φ) (hg : Smooth2 ψ) (hk : Smooth2 γ) :
    Vacuum φ ψ γ ↔ Equations φ ψ γ :=
  vacuum_iff hf.regular hg.regular hk.regular

#print axioms components
#print axioms Ric_eq
#print axioms ricci_zero_iff
#print axioms vacuum_iff
#print axioms vacuum_iff_C2

end ADM.Gowdy.Cross
