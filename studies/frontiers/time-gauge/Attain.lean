import Frontiers.time_gauge.extensions.FieldSource

/-! Attain the full contrast bound in the constrained field, including
the constant-background case (where the envelopes need correction). -/
namespace SizeIVP
open SizeRead Complex Filter Topology Modes
noncomputable section

def balanced : Triple := fun i => if i = 1 then (Real.sqrt 2:ℂ) else 1

theorem balanced_size : ‖fringe balanced‖ = 1/4 := by
  have e : ‖(Real.sqrt 2:ℂ)‖^2 = 2 := by
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.sq_sqrt (by norm_num)]
  rw [fringe_norm,mass]
  norm_num only [balanced,show (0:Fin 3) ≠ 1 by decide,show (2:Fin 3) ≠ 1 by decide,
    if_neg,if_true,norm_one,e]

theorem choose_profile {k q e : ℝ} (hk : 0 < k) (hq : 0 ≤ q) (he : 0 < e)
    (x : Triple) (hx : ∀ i, x i ≠ 0) :
    ∃ u : Triple, (∀ i, u i ≠ 0) ∧ remaining k q e u = x := by
  have n (i : Fin 3) : (ratio k q (level e i) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (ratio_pos hk (by unfold level;positivity) hq).ne'
  refine ⟨fun i => x i / (ratio k q (level e i):ℂ),
    fun i => div_ne_zero (hx i) (n i),?_⟩
  exact funext fun i => mul_div_cancel₀ _ (n i)

theorem attain {ι : Type*} [Fintype ι] [DecidableEq ι] (count : 2 ≤ Fintype.card ι)
    {m k q : ℝ} (hm : 0 < m) (hk : 0 < k) (lo : 0 ≤ q) (hi : q ≤ 1/3) :
    ∃ (x : Fin 3 → States ι) (Ψ Ψ' : ℝ → States ι) (u : Triple),
      levelsAt m x ∧ orthogonal x ∧ fieldEq k q m Ψ Ψ' ∧ make x (sample x Ψ) = Ψ ∧
      (∀ i, u i ≠ 0) ∧ growing k q (2*m) u (sample x Ψ) ∧
      remaining k q (2*m) u = balanced ∧ swing (sample x Ψ) (1/4) ∧
      ¬ fits (sample x Ψ) := by
  have nz (i : Fin 3) : balanced i ≠ 0 := by
    unfold balanced
    split
    · exact ofReal_ne_zero.mpr (by positivity)
    exact one_ne_zero
  obtain ⟨u,n,r⟩ := choose_profile hk lo (by positivity : 0 < 2*m) balanced nz
  obtain ⟨x,Ψ,Ψ',a,b,c,d,g⟩ := instantiate hk (by linarith : -1 < q) hm count u
  have w := swings hk (by positivity : 0 < 2*m) hi (n 0) g
  rw [r,balanced_size] at w
  exact ⟨x,Ψ,Ψ',u,a,b,c,d,n,g,r,w,separates w (by norm_num)⟩

end
end SizeIVP
