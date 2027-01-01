import GowdyCrossRankLocal

/-! # Exact criterion for diagonalization through first order at a point

A vanishing shape Jacobian suffices for a basis at a single point.
This construction permits the basis to depend on that point. -/

noncomputable section
namespace ADM.Gowdy.Cross
open Filter
open scoped Topology
set_option maxHeartbeats 850000
set_option maxRecDepth 2800

variable {φ ψ γ : Field} {p : ℝ × ℝ} {a b c d : ℝ}

private theorem rank_slope {u v s t : ℝ} (hr : u*t-s*v = 0) (hn : ¬(v = 0 ∧ t = 0)) :
    ∃ m : ℝ, u+m*v = 0 ∧ s+m*t = 0 := by
  by_cases hv : v = 0
  · have ht : t ≠ 0 := fun h => hn ⟨hv,h⟩
    rw [hv,mul_zero,sub_zero] at hr
    refine ⟨-s/t,?_,?_⟩
    · rw [(mul_eq_zero.mp hr).resolve_right ht,hv,mul_zero,add_zero]
    rw [div_mul_cancel₀ _ ht,add_neg_cancel]
  refine ⟨-u/v,?_,?_⟩
  · rw [div_mul_cancel₀ _ hv,add_neg_cancel]
  field_simp
  linear_combination -hr

variable (hφ : Regular φ) (hψ : Regular ψ) (p : ℝ × ℝ) (hp : 0 < p.1)
include hφ hψ hp

private theorem diagonalJet_of_slope (m : ℝ)
    (ht : dt φ p - 1/p.1 + m*dt ψ p = 0) (hx : dx φ p + m*dx ψ p = 0) :
    DiagonalJet φ ψ p := by
  let r := Real.sqrt (m^2 + weight φ p)
  have hw := weight_pos φ hp
  have hr : 0 < r := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hw)
  have hr₂ : r^2 = m^2 + weight φ p :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) hw.le)
  let a := m + r
  let c := m - r
  let b := 1 - a*ψ p
  let d := 1 - c*ψ p
  have hA : b+a*ψ p = 1 := sub_add_cancel _ _
  have hB : d+c*ψ p = 1 := sub_add_cancel _ _
  have hsum : a+c = 2*m := by dsimp only [a,c]; ring
  have hprod : a*c = -weight φ p := by
    dsimp only [a,c]
    linear_combination -hr₂
  have hdet : a*d-b*c ≠ 0 := by
    have h : a*d-b*c = 2*r := by dsimp only [a,b,c,d]; ring
    rw [h]
    exact (mul_pos zero_lt_two hr).ne'
  have h₀ : orbitCross φ ψ a b c d p = 0 := by
    rw [orbitCross,hA,hB,mul_one,mul_one,hprod,weight_eq,neg_mul,
      div_mul_cancel₀ _ (fiberY_pos φ p hp).ne',neg_add_cancel]
  refine ⟨a,b,c,d,hdet,h₀,?_,?_⟩
  · rw [orbitCross_t hφ hψ p hp,h₀,hA,hB,mul_one,mul_one,mul_one,mul_one,hsum,
      mul_zero,zero_add]
    linear_combination 2*fiberZ φ p*ht
  · rw [orbitCross_x hφ hψ p hp,h₀,hA,hB,mul_one,mul_one,mul_one,mul_one,hsum,
      mul_zero,zero_add]
    linear_combination 2*fiberZ φ p*hx

theorem diagonalJet_of_jac (h : jac φ ψ p = dx ψ p / p.1) : DiagonalJet φ ψ p := by
  by_cases hz : dt ψ p = 0 ∧ dx ψ p = 0
  · have h₀ : orbitCross φ ψ 1 (-ψ p) 0 1 p = 0 := by simp [orbitCross]
    refine ⟨1,-ψ p,0,1,by simp,h₀,?_,?_⟩
    · rw [orbitCross_t hφ hψ p hp,h₀,hz.1]
      ring
    · rw [orbitCross_x hφ hψ p hp,h₀,hz.2]
      ring
  have hr : (dt φ p - 1/p.1)*dx ψ p - dx φ p*dt ψ p = 0 := by
    unfold jac at h
    linear_combination h
  obtain ⟨m,ht,hx⟩ := rank_slope hr hz
  exact diagonalJet_of_slope hφ hψ p hp m ht hx

theorem diagonalJet_iff : DiagonalJet φ ψ p ↔ jac φ ψ p = dx ψ p / p.1 :=
  ⟨jac_of_diagonalJet hφ hψ p hp,diagonalJet_of_jac hφ hψ p hp⟩

theorem diagonalJet_iff_shape :
    DiagonalJet φ ψ p ↔ jac (fun q => φ q - Real.log q.1) ψ p = 0 := by
  rw [shape_jac hφ p hp,sub_eq_zero,diagonalJet_iff hφ hψ p hp]

#print axioms diagonalJet_of_jac
#print axioms diagonalJet_iff
#print axioms diagonalJet_iff_shape

end ADM.Gowdy.Cross
