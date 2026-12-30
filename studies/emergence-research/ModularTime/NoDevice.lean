import ModularTime.NoTilt

noncomputable section
namespace ModularTime.Depth
open Real
open scoped InnerProductSpace ComplexConjugate

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {u : ι → H} {v : ι → G} {W : H →ₗᵢ[ℂ] G} {w : G} {b : ι} {d : ℝ}

theorem fromExtra (p : 0 < d) (small : d ≤ 1) (unit : ‖w‖ = 1)
    (orth : ∀ x, ⟪W x,w⟫_ℂ = 0) (rows : ∀ i, i ≠ b → v i = W (u i))
    (l : H) (β : ℂ) (err : ‖l‖ ≤ d^2) (size : d/2 ≤ ‖β‖) (top : ‖β‖ ≤ d)
    (eq : v b = W (u b) + W l + β • w) : Tilt u v W w b d := by
  refine ⟨p,small,unit,orth,rows,?_,?_,?_⟩
  · rw [eq,inner_add_left,inner_add_left,orth,orth,inner_smul_left,self unit,zero_add,
      zero_add,mul_one,Complex.norm_conj]
    exact size
  · rw [eq,show W (u b)+W l+β • w-W (u b) = W l+β • w by abel]
    refine (norm_add_le _ _).trans ?_
    rw [W.norm_map,norm_smul,unit,mul_one]
    nlinarith
  · intro z
    rw [eq,inner_sub_right,inner_add_right,inner_add_right,inner_smul_right,orth,mul_zero,
      add_zero, add_sub_cancel_left,LinearIsometry.inner_map_map]
    exact (norm_inner_le_norm _ _).trans (by
      rw [mul_comm];exact mul_le_mul_of_nonneg_right err (norm_nonneg _))

namespace Tilt
variable (p : Tilt u v W w b d)
include p

theorem comp (hu : Unit u) (hv : Unit v) {K : ℝ} (a : 0 ≤ K)
    (bnd : ∀ l x, variation u l x ≤ K*‖x‖) :
    Comparison u v (inject u v W w b) W K (4*d) := by
  refine ⟨p.link hu hv,a,bnd,fun x => ?_,p.inside⟩
  have t := p.pos
  exact (p.close x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem fresh {x : H} (h : ‖x‖ = 1) : ready (inject u v W w b) W (4*d) x (W x) := by
  have r := p.close x
  rw [norm_sub_rev,h,mul_one] at r
  refine ⟨⟨h,by linarith [p.pos],fun z => ?_⟩,by rw [W.norm_map,h]⟩
  simp only [sub_self,inner_zero_right,norm_zero]
  positivity

theorem restart (hu : Unit u) (hv : Unit v) (i : ι) :
    ready (inject u v W w b) W (4*d) (u i) (v i) := by
  refine ⟨⟨hu i,?_,p.inside i⟩,hv i⟩
  rw [norm_sub_rev]; exact (p.link hu hv).near i

end Tilt

/-- One constant K for all tilts of one fixed finite list of yes lines. -/
theorem adaptive [Finite ι] (hu : Unit u) (overlap : ∀ i j, 1/2 ≤ ‖⟪u i,u j⟫_ℂ‖) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {v : ι → G} {W : H →ₗᵢ[ℂ] G} {w : G} {b : ι} {d c a r : ℝ} {N L : ℕ},
    Unit v → Tilt u v W w b d → 0 < c → c ≤ 1 →
    Decides u v (ready (inject u v W w b) W (4*d)) L c N a r →
    (a-r)^2 ≤ 4*N*pay K (4*d) c L := by
  obtain ⟨K,k,t⟩ := bounded hu
  refine ⟨K,k,?_⟩
  intro v W w b d c a r N L hv p
  exact fun l h g => advantage (p.comp hu hv k t) overlap l h g

end ModularTime.Depth

