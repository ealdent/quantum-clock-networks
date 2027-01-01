import TorusShellHusimi

/-! # A quadratic number of genuine polarized torus sites in every outer two-layer shell -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open LatticeCharge (idx)

def cost (i : Site) := LatticeAtlas.length (idx i 0) + TensorForm.K (idx i 0)

theorem envelope_eq (i : Site) :
    LatticeAtlas.envelope (idx i 0) = Real.exp (-cost i) := rfl

private def grid (l u v : ℕ) : Site :=
  (⟨![(l:ℤ),(u:ℤ)+1,(v:ℤ)+1], by
    simp [TensorForm.Forward]
    omega⟩,0)

private theorem grid_cost (l u v : ℕ) :
    cost (grid l u v) = (l:ℝ) + (u+1) + (v+1) +
      Real.sqrt ((l:ℝ)^2 + (u+1)^2 + (v+1)^2) := by
  simp [grid,cost,LatticeAtlas.length,TensorForm.K,idx,LatticeTT.freq,LatticeTT.freqSq,
    Fin.sum_univ_succ,abs_of_nonneg,add_assoc]
  rw [abs_of_nonneg (by positivity : 0 ≤ (u:ℝ)+1),abs_of_nonneg (by positivity : 0 ≤ (v:ℝ)+1)]
  ring

private theorem grid_step (l u v : ℕ) : cost (grid (l+1) u v) ≤ cost (grid l u v) + 2 := by
  let r := (l:ℝ)^2 + (u+1)^2 + (v+1)^2
  have hr : (l:ℝ) ≤ Real.sqrt r :=
    (Real.le_sqrt (by positivity) (by unfold r; positivity)).mpr (by
      unfold r; linarith [sq_nonneg ((u:ℝ)+1),sq_nonneg ((v:ℝ)+1)])
  have h : Real.sqrt (((l:ℝ)+1)^2 + (u+1)^2 + (v+1)^2) ≤ Real.sqrt r + 1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hs := Real.sq_sqrt (show 0 ≤ r by unfold r; positivity)
    unfold r at *
    nlinarith
  rw [grid_cost,grid_cost,Nat.cast_add,Nat.cast_one]
  unfold r at h
  linarith

private theorem grid_exists {n : ℝ} {u v : ℕ}
    (hu : (u:ℝ)+1 ≤ n/8) (hv : (v:ℝ)+1 ≤ n/8) :
    ∃ l : ℕ, n-2 < cost (grid l u v) ∧ cost (grid l u v) ≤ n := by
  have hf : cost (grid 0 u v) ≤ n := by
    have h : Real.sqrt ((0:ℝ)^2 + (u+1)^2 + (v+1)^2) ≤ (u:ℝ)+1 + (v+1) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by nlinarith [show 0 ≤ ((u:ℝ)+1) * (v+1) by positivity]⟩
    rw [grid_cost,Nat.cast_zero]
    linarith
  have he : ∃ k : ℕ, n < cost (grid k u v) := by
    obtain ⟨k,hk⟩ := exists_nat_gt n
    exact ⟨k,by rw [grid_cost]; exact hk.trans_le (by
      linarith [Real.sqrt_nonneg ((k:ℝ)^2 + (u+1)^2 + (v+1)^2),
        Nat.cast_nonneg (α:=ℝ) u,Nat.cast_nonneg (α:=ℝ) v])⟩
  classical
  have hh := Nat.find_spec he
  have hne : Nat.find he ≠ 0 := by intro hh0; rw [hh0] at hh; exact not_lt.mpr hf hh
  refine ⟨Nat.find he - 1,?_,le_of_not_gt (Nat.find_min he (by omega))⟩
  have hs := grid_step (Nat.find he - 1) u v
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hne)] at hs
  linarith




/-- Each transverse pair gives a distinct oriented ray. The first polarization
alone already supplies this many sites. -/
theorem outer (n : ℝ) : ∃ S : Finset Site, S.card = ⌊n/8⌋₊ ^ 2 ∧
    ∀ i ∈ S, n-2 < cost i ∧ cost i ≤ n := by
  classical
  let N := ⌊n/8⌋₊
  have h : ∀ u : Fin N, (u.val:ℝ)+1 ≤ n/8 := by
    intro u
    have he : 0 < ⌊n/8⌋₊ := lt_of_le_of_lt (Nat.zero_le _) u.isLt
    have h1 : u.val + 1 ≤ ⌊n/8⌋₊ := u.isLt
    have h2 := Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp he))
    exact le_trans (by exact_mod_cast h1) h2
  choose l hl using fun p : Fin N × Fin N => grid_exists (h p.1) (h p.2)
  let g : Fin N × Fin N → Site := fun p => grid (l p) p.1.val p.2.val
  have hinj : Function.Injective g := by
    intro p q hp
    have hv (k : I) := congrArg (fun i : Site => i.1.val k) hp
    exact Prod.ext (Fin.ext (by simpa [g,grid] using hv 1))
      (Fin.ext (by simpa [g,grid] using hv 2))
  refine ⟨Finset.univ.image g,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin,sq]
  intro i hi
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hi
  exact hl p

#print axioms outer

end ADM.Quantum.AntiWick.Infinite.Shell
