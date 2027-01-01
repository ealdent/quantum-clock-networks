import GowdyVolumeSitesLocal

/-! # Exact commutation at distinct rotor sites -/
noncomputable section
namespace ADM.Gowdy.VolumeSites
open VolumeGraph VolumeRotor VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200
open VolumeInfluence (comm Rate)

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ} {Q : ZMod N → SiteOp N m}
local notation "A" => lattice N m δ η hbar
local notation "F" => X N m δ η hbar Q

private theorem op_smul_right {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E →L[ℂ] E} (hx : Commute x y) (a : ℝ) : Commute x (a • y) :=
  hx.smul_right a

private theorem op_smul_left {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E →L[ℂ] E} (hx : Commute x y) (a : ℝ) : Commute (a • x) y :=
  hx.smul_left a

private theorem read_move {i j : ZMod N} (hij : i ≠ j)
    (f : ZMod m × ZMod m → ℝ) (u : ZMod m × ZMod m) (a b : ℝ) :
    Commute (diagonal (fun c : Config N m => f (c i))) (momentum a b j u) := by
  show _ * _ = _ * _
  ext x c
  simp only [ContinuousLinearMap.mul_apply,diagonal_apply,momentum_apply,Pi.add_apply,
    Pi.sub_apply,kick_apply,if_neg hij,add_zero,sub_zero]
  ring

private theorem move_move (i j : ZMod N) (u v : ZMod m × ZMod m) (a b e f : ℝ) :
    Commute (momentum a b i u) (momentum e f j v) := by
  show _ * _ = _ * _
  ext x c
  have h₁ : c + kick i u + kick j v = c + kick j v + kick i u := by abel
  have h₂ : c + kick i u - kick j v = c - kick j v + kick i u := by abel
  have h₃ : c - kick i u + kick j v = c + kick j v - kick i u := by abel
  have h₄ : c - kick i u - kick j v = c - kick j v - kick i u := by abel
  simp only [ContinuousLinearMap.mul_apply,momentum_apply]
  erw [h₁,h₂,h₃,h₄]
  ring

private inductive Field (i : ZMod N) : SiteOp N m → Prop
  | read (f : ZMod m × ZMod m → ℝ) : Field i (diagonal (fun c : Config N m => f (c i)))
  | move (a b : ℝ) (u : ZMod m × ZMod m) : Field i (spacing N • momentum a b i u)

private theorem Field.commutes {i j : ZMod N} {x y : SiteOp N m} (hij : i ≠ j)
    (hx : Field i x) (hy : Field j y) : Commute x y := by
  cases hx with
  | read f =>
    cases hy with
    | read g =>
      show _ * _ = _ * _
      ext v c
      simp only [ContinuousLinearMap.mul_apply,diagonal_apply]
      exact mul_left_comm _ _ _
    | move a b u => exact op_smul_right (read_move hij f u a b) _
  | move a b u =>
    cases hy with
    | read g => exact op_smul_left (read_move hij.symm g u a b).symm _
    | move e f v => exact op_smul_right (op_smul_left (move_move i j u v a b e f) _) _

private theorem six {r : Fin 7} (h : r ≠ 0) :
    r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega

private theorem X_field (i : ZMod N) {r : Fin 7} (h : r ≠ 0) : Field i (F (i,r)) := by
  rcases six h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Field.read (fun z => δ * (z.1.valMinAbs : ℝ))
  · exact Field.move δ hbar (1,0)
  · exact Field.read (fun z => η * (z.2.valMinAbs : ℝ))
  · exact Field.move η hbar (0,1)
  · exact Field.read (fun z => Real.exp (δ * (z.1.valMinAbs : ℝ)))
  · exact Field.read (fun z => Real.exp (-(δ * (z.1.valMinAbs : ℝ))))

theorem Valid.distant (h : Valid N m δ η hbar Q) : Distant F := by
  rintro ⟨i,k⟩ j hij r hr
  by_cases hk : k = 0
  · subst k
    rw [X_zero]
    rcases six hr with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.q i j hij
    · exact op_smul_right (h.p i j hij) (spacing N)
    · exact h.ψ i j hij
    · exact op_smul_right (h.M i j hij) (spacing N)
    · exact h.up i j hij
    · exact h.down i j hij
  exact Field.commutes hij (X_field i hk) (X_field j hr)


#print axioms Valid.distant
end ADM.Gowdy.VolumeSites
