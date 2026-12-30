import ModularTime.StepMoments

noncomputable section
namespace ModularTime.ReturnSteps
open Set Filter Submodule
open scoped InnerProductSpace Topology

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

variable {A : Action 𝕜 H} {B : Action 𝕜 K} {W : H →ₗᵢ[𝕜] K} {h s : ℝ}

variable {J : Type*} [Fintype J] {ℓ : J → ℕ} {y : J → H} {z : J → K}

theorem on_basis {I : Type*} [Fintype I] (e : Module.Basis I 𝕜 H)
    (a : ∀ i, W (A.U h (e i)) = B.U h (W (e i))) :
    Matches A B W h := by
  intro x
  rw [← e.sum_repr x]
  simp only [map_sum,map_smul,a]

omit [Fintype J] in
theorem Krylov.next (A : Action 𝕜 H) (h : ℝ) (y : J → H) (i : Slots ℓ) :
    A.U h (Krylov A h ℓ y i) = A.U (((i.snd.val+1:ℕ):ℝ)*h) (y i.fst) := by
  simp only [Krylov,← A.add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  rw [add_comm]

variable {e : Module.Basis (Slots ℓ) 𝕜 H}

omit [Fintype J] in
theorem begins (pos : ∀ j, 0 < ℓ j)
    (he : ∀ i, e i = Krylov A h ℓ y i) (w : ∀ i, W (e i) = Krylov B h ℓ z i) :
    ∀ i, W (y i) = z i := by
  intro i
  have h' := w ⟨i,0,pos i⟩
  simpa only [he,Krylov,Nat.cast_zero,zero_mul,A.zero,B.zero] using h'

theorem Moment.step (m : Moment A B h ℓ y z)
    (he : ∀ i, e i = Krylov A h ℓ y i) (w : ∀ i, W (e i) = Krylov B h ℓ z i) :
    Matches A B W h := by
  apply on_basis e
  intro i
  apply saturate e
  · simp only [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]
  intro j
  rw [w,w,he,he,Krylov.next,Krylov.next]
  exact m.pair _ _ _ _ i.snd.isLt j.snd.isLt.le

end ModularTime.ReturnSteps

