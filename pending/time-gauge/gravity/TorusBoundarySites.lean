import TorusBoundaryPolarization

/-! # A nonvanishing triangle with three independent site variables -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

open TensorForm (Ray)
open ScaleTT (waveRay₁ waveRay₂ waveRay₃ waveSites wave_mem₁ wave_mem₂ wave_mem₃)
open EinsteinVertex (k₁ k₂ k₃ A₁ A₂ A₃)

theorem entry_ne {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {p q k : E}
    {A B C : Fin 2 → E} (hp : spans p A) (hq : spans q B) (hk : spans k C)
    (h : D p q k ≠ 0) : ∃ i j l, D (A i) (B j) (C l) ≠ 0 := by
  rcases hp with ⟨x,y,rfl⟩
  rcases hq with ⟨v,w,rfl⟩
  rcases hk with ⟨t,u,rfl⟩
  by_contra! he
  apply h
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    he,smul_zero,add_zero]

theorem site_ne {r p : Ray} (h : r ≠ p) (x y : Fin 2) :
    ((r,x) : Site) ≠ ((p,y) : Site) :=
  fun e => h (congrArg Prod.fst e)

theorem triangle (u : Atlas s c) :
    ∃ i j k : Site, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ third u.hw (s,0,0) (P i) (P j) (Q k) ≠ 0 := by
  let hn : 0 < 1 := Nat.zero_lt_one
  let hS : waveSites 1 hn ⊆ waveSites 1 hn := Finset.Subset.refl _
  have h₁₂ : waveRay₁ 1 hn ≠ waveRay₂ 1 hn := by
    intro h
    have e := congrArg (fun r : Ray => r.val 0) h
    norm_num [waveRay₁,waveRay₂,k₁,k₂] at e
  have h₁₃ : waveRay₁ 1 hn ≠ waveRay₃ 1 hn := by
    intro h
    have e := congrArg (fun r : Ray => r.val 1) h
    norm_num [waveRay₁,waveRay₃,k₁,k₃] at e
  have h₂₃ : waveRay₂ 1 hn ≠ waveRay₃ 1 hn := by
    intro h
    have e := congrArg (fun r : Ray => r.val 0) h
    norm_num [waveRay₂,waveRay₃,k₂,k₃] at e
  have hp := p_span _ (wave_mem₁ hn hS) A₁
  have hq := p_span _ (wave_mem₂ hn hS) A₂
  have hk := q_span _ (wave_mem₃ hn hS) A₃
  rcases distinct_cross hn hS u with h | h
  · obtain ⟨x,y,z,h⟩ := entry_ne (D:=third u.hw (s,0,0)) hp hq hk h
    exact ⟨_,_,_,site_ne h₁₂ x y,site_ne h₁₃ x z,site_ne h₂₃ y z,h⟩
  · obtain ⟨x,y,z,h⟩ := entry_ne (D:=third u.hw (s,0,0)) hq hp hk h
    exact ⟨_,_,_,site_ne h₁₂.symm x y,site_ne h₂₃ x z,site_ne h₁₃ y z,h⟩

#print axioms entry_ne
#print axioms triangle

end ADM.Quantum.TorusAtlas.Clip.Boundary
