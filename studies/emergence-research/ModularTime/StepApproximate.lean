import ModularTime.StepLengths

noncomputable section
namespace ModularTime.ReturnSteps
open Set Filter Submodule
open scoped InnerProductSpace Topology

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {A : Action 𝕜 H} {h : ℝ}
variable {J : Type*} {ℓ : J → ℕ} {y : J → H}

theorem backward [FiniteDimensional 𝕜 H] (M : Submodule 𝕜 H)
    (up : ∀ x ∈ M, A.U h x ∈ M) {x} (hx : x ∈ M) : A.U (-h) x ∈ M := by
  let L : M →ₗ[𝕜] M := (A.U h).toLinearEquiv.toLinearMap.restrict up
  have hi : Function.Injective L := by
    intro v w e
    exact Subtype.ext ((A.U h).injective (congrArg Subtype.val e))
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hi ⟨x,hx⟩
  have e : A.U h v.val = x := congrArg Subtype.val hv
  rw [← e,← A.add,neg_add_cancel,A.zero]
  exact v.property

theorem multiples [FiniteDimensional 𝕜 H] (M : Submodule 𝕜 H)
    (up : ∀ x ∈ M, A.U h x ∈ M) {x} (hx : x ∈ M) (j : ℤ) :
    A.U ((j:ℝ)*h) x ∈ M := by
  induction j using Int.induction_on with
  | zero => simpa only [Int.cast_zero,zero_mul,A.zero] using hx
  | succ n ih =>
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul,add_comm,A.add]
    exact up _ ih
  | pred n ih =>
    rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul,sub_eq_add_neg,add_comm,A.add]
    exact backward M up ih

def mesh (t h : ℝ) := (↑⌊t/h⌋:ℝ)*h

theorem mesh_limit (t : ℝ) : Tendsto (mesh t) (𝓝[>] 0) (𝓝 t) := by
  have zero : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have lo : Tendsto (fun h : ℝ => t-h) (𝓝[>] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x:=t)).sub zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0<h)
    have he := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (t/h))
    unfold mesh
    linarith
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0<h)
    exact (le_div_iff₀ hh).mp (Int.floor_le _)

end ModularTime.ReturnSteps

