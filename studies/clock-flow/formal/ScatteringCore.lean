import ClockFlow.BeyondWindow

/-! Core convergence of local fields implies strong convergence of
their bounded resolvents on the embedded sector. Dense ranges for
both signs are the essential self-adjointness input. -/
noncomputable section
namespace ClockFlow.Scattering
open Filter Topology Set
variable {H E I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {l : Filter I} {J : H →ₗᵢ[ℂ] E} {X Y : I → E →ₗ[ℂ] E}
    {U V : H →ₗ[ℂ] H} {r s : ℝ} {x y : H}

theorem core {D : Set H} {A : I → E →ₗ[ℂ] E} {Z : H → H} (u : ℂ)
    (p : Limited X 1) (q : ∀ x, ‖U x‖ ≤ ‖x‖)
    (i : ∀ n v, X n (A n v+u • v)=v) (j : ∀ x ∈ D, U (Z x+u • x)=x)
    (d : Dense ((fun x => Z x+u • x) '' D))
    (h : ∀ x ∈ D, Tendsto (fun n => A n (J x)) l (𝓝 (J (Z x)))) (x : H) :
    Near l J X U x := by
  apply on_dense p (s := 1) (by simpa using q) d _ x
  rintro _ ⟨y,m,rfl⟩
  rw [Near,j y m]
  have w := (h y m).const_sub (J (Z y))
  rw [sub_self] at w
  have z := tendsto_zero_iff_norm_tendsto_zero.mp w
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z
    (fun _ => dist_nonneg)
  intro n
  have a := p n (J (Z y)-A n (J y))
  rw [one_mul,show J (Z y)-A n (J y) =
      J (Z y+u • y)-(A n (J y)+u • J y) by rw [map_add,map_smul]; abel,
    map_sub,i] at a
  simpa only [dist_eq_norm,map_add,map_smul,add_sub_add_right_eq_sub] using a

theorem cayley (p : Near l J X U x) (z : ℂ) :
    Near l J (fun i => LinearMap.id-z • X i) (LinearMap.id-z • U) x := by
  have d : Tendsto (fun i => X i (J x)) l (𝓝 (J (U x))) := p
  simpa [Near] using (d.const_smul z).const_sub (J x)

end ClockFlow.Scattering
