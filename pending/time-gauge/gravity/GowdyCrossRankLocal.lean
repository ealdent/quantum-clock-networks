import GowdyCrossRankBase

/-! # A local rank obstruction to one diagonal orbit frame

After eliminating the value of the mixed entry, the same linear functional
annihilates the time and space derivatives of (φ − log T, ψ). Its coefficients
cannot vanish simultaneously in an invertible frame. -/

noncomputable section
namespace ADM.Gowdy.Cross
open Filter
open scoped Topology
set_option maxHeartbeats 850000
set_option maxRecDepth 2800

variable {φ ψ γ : Field} {p : ℝ × ℝ} {a b c d : ℝ}

theorem diagonalJet_of_local_diagonal (hdet : a*d-b*c ≠ 0)
    (h : ∀ᶠ q in 𝓝 p, orbitCross φ ψ a b c d q = 0) : DiagonalJet φ ψ p := by
  have ht : Tendsto (fun t => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuous_id.prodMk continuous_const).tendsto _
  have hx : Tendsto (fun x => (p.1,x)) (𝓝 p.2) (𝓝 p) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have et : (fun t => orbitCross φ ψ a b c d (t,p.2)) =ᶠ[𝓝 p.1] fun _ => 0 :=
    ht.eventually h
  have ex : (fun x => orbitCross φ ψ a b c d (p.1,x)) =ᶠ[𝓝 p.2] fun _ => 0 :=
    hx.eventually h
  exact ⟨a,b,c,d,hdet,h.self_of_nhds,
    et.deriv_eq.trans (hasDerivAt_const _ _).deriv,
    ex.deriv_eq.trans (hasDerivAt_const _ _).deriv⟩

private theorem rank_drop {A B u v s t : ℝ} (hdet : a*B-c*A ≠ 0)
    (ht : 2*A*B*u + (a*B+c*A)*v = 0) (hx : 2*A*B*s + (a*B+c*A)*t = 0) :
    u*t-s*v = 0 := by
  have h₁ : 2*A*B*(u*t-s*v) = 0 := by linear_combination t*ht-v*hx
  have h₂ : (a*B+c*A)*(u*t-s*v) = 0 := by linear_combination u*hx-s*ht
  apply (mul_eq_zero.mp (show (a*B-c*A)^2*(u*t-s*v) = 0 from ?_)).resolve_left
    (pow_ne_zero 2 hdet)
  linear_combination (a*B+c*A)*h₂-2*a*c*h₁

variable (hφ : Regular φ) (hψ : Regular ψ) (p : ℝ × ℝ) (hp : 0 < p.1)
include hφ hp

theorem shape_jac (ψ : Field) :
    jac (fun q => φ q - Real.log q.1) ψ p = jac φ ψ p - dx ψ p / p.1 := by
  have ht : dt (fun q => φ q - Real.log q.1) p = dt φ p - 1/p.1 := by
    simpa only [one_div] using ((hφ.t p hp).sub (Real.hasDerivAt_log hp.ne')).deriv
  have hx : dx (fun q => φ q - Real.log q.1) p = dx φ p :=
    ((hφ.x p hp).sub_const (Real.log p.1)).deriv
  rw [jac,jac,ht,hx]
  ring

include hψ

theorem jac_of_diagonalJet (h : DiagonalJet φ ψ p) : jac φ ψ p = dx ψ p / p.1 := by
  obtain ⟨a,b,c,d,hdet,h₀,ht,hx⟩ := h
  rw [orbitCross_t hφ hψ p hp,h₀,mul_zero,zero_add] at ht
  rw [orbitCross_x hφ hψ p hp,h₀,mul_zero,zero_add] at hx
  have hZ := (fiberZ_pos φ p).ne'
  have hd : a*(d+c*ψ p)-c*(b+a*ψ p) ≠ 0 := by
    convert hdet using 1
    ring
  have hr := rank_drop hd ((mul_eq_zero.mp ht).resolve_left hZ)
    ((mul_eq_zero.mp hx).resolve_left hZ)
  unfold jac
  linear_combination hr

theorem jac_of_local_diagonal (hdet : a*d-b*c ≠ 0)
    (h : ∀ᶠ q in 𝓝 p, orbitCross φ ψ a b c d q = 0) : jac φ ψ p = dx ψ p / p.1 :=
  jac_of_diagonalJet hφ hψ p hp (diagonalJet_of_local_diagonal hdet h)

theorem jac_of_diagonal (hdet : a*d-b*c ≠ 0)
    (h : ∀ q : ℝ × ℝ, 0 < q.1 → orbitCross φ ψ a b c d q = 0) :
    jac φ ψ p = dx ψ p / p.1 := by
  refine jac_of_local_diagonal hφ hψ p hp hdet ?_
  filter_upwards [(continuous_fst.tendsto p).eventually (lt_mem_nhds hp)] with q hq
  exact h q hq

#print axioms diagonalJet_of_local_diagonal
#print axioms shape_jac
#print axioms jac_of_diagonalJet
#print axioms jac_of_local_diagonal
#print axioms jac_of_diagonal

end ADM.Gowdy.Cross
