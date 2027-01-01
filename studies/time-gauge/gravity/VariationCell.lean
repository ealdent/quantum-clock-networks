import PeriodicSpace

/-!
# Compactness and faithfulness of the periodic mean

A closed fundamental cell suffices for every scalar field in the chart.
The mean of a square vanishes only if the field itself vanishes.
-/

noncomputable section
namespace TorusSpace
open Filter Set
open scoped Topology

private abbrev length := 2 * Real.pi
private def box : Set Point := Icc 0 (fun _ => length)

/-- Every point has a single representative valid for all periodic fields. -/
private theorem representative (x : Point) : ∃ y ∈ box, ∀ f : R, eval y f = eval x f := by
  obtain ⟨a, ha⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 0) 0).exists
  obtain ⟨b, hb⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 1) 0).exists
  obtain ⟨c, hc⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 2) 0).exists
  rw [zero_add] at ha hb hc
  let y := x - a • (length • axis 0) - b • (length • axis 1) - c • (length • axis 2)
  refine ⟨y, ?_, fun f => ?_⟩
  · have bounds (i : Fin 3) : y i ∈ Icc (0 : ℝ) length := by
      fin_cases i
      · simpa [y, axis, length, mul_comm] using Ico_subset_Icc_self ha
      · simpa [y, axis, length, mul_comm] using Ico_subset_Icc_self hb
      · simpa [y, axis, length, mul_comm] using Ico_subset_Icc_self hc
    exact ⟨fun i => (bounds i).1, fun i => (bounds i).2⟩
  · unfold y length
    exact ((periodic f 2).sub_zsmul_eq c).trans
      (((periodic f 1).sub_zsmul_eq b).trans ((periodic f 0).sub_zsmul_eq a))

/-- Pointwise neighborhoods of (0,x) give a single parameter neighborhood
    for the entire space, since the fields share a compact period cell. -/
theorem uniform_cell (A : ℝ → R) (P : ℝ → Prop)
    (h : ∀ x : Point, ∀ᶠ y : ℝ × Point in 𝓝 (0, x), P (eval y.2 (A y.1))) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, P (eval x (A t)) := by
  let U : Set (ℝ × Point) := {y | P (eval y.2 (A y.1))}
  have sub : ({0} : Set ℝ) ×ˢ box ⊆ interior U := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    have e : t = 0 := ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h x)
  obtain ⟨u,v,ou,_,hu,hv,uv⟩ := generalized_tube_lemma isCompact_singleton
    (show IsCompact box from isCompact_Icc) isOpen_interior sub
  filter_upwards [ou.mem_nhds (hu (mem_singleton (0 : ℝ)))] with t ht
  intro x
  obtain ⟨y, hy, he⟩ := representative x
  rw [← he (A t)]
  change (t, y) ∈ U
  exact interior_subset (uv (show (t, y) ∈ u ×ˢ v from ⟨ht, hv hy⟩))

private def sweep (i : Fin 3) (f : Point → ℝ) (x : Point) :=
  ∫ t in (0 : ℝ)..length, f (x + t • axis i)

private theorem sweep_cont (i : Fin 3) {f : Point → ℝ} (hf : Continuous f) :
    Continuous (sweep i f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t => f (x + t • axis i)) (by unfold Function.uncurry; fun_prop) 0 length

private theorem sweep_nn (i : Fin 3) {f : Point → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∀ x, 0 ≤ sweep i f x :=
  fun _ => intervalIntegral.integral_nonneg Real.two_pi_pos.le (fun _ _ => hf _)

private theorem sweep_pos (i : Fin 3) {f : Point → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (x : Point) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) length)
    (hp : 0 < f (x + t • axis i)) : 0 < sweep i f x :=
  intervalIntegral.integral_pos Real.two_pi_pos
    (show Continuous (fun s : ℝ => f (x + s • axis i)) by fun_prop).continuousOn
    (fun _ _ => hn _) ⟨t, ht, hp⟩

private theorem coords (a b c : ℝ) :
    (0 : Point) + a • axis 0 + b • axis 1 + c • axis 2 = ![a, b, c] := by
  funext i
  fin_cases i <;> simp [axis]

/-- The average of a nonnegative field is positive if it is positive anywhere. -/
theorem avg_pos_of_point (f : R) (hn : ∀ x, 0 ≤ eval x f) (x : Point)
    (hx : 0 < eval x f) : 0 < avg f := by
  obtain ⟨y, hy, he⟩ := representative x
  have hyi (i : Fin 3) : y i ∈ Icc (0 : ℝ) length := ⟨hy.1 i, hy.2 i⟩
  have ey : ![y 0, y 1, y 2] = y := by funext i; fin_cases i <;> rfl
  let F := fun z => eval z f
  have hc : Continuous F := (smooth f).continuous
  have last := sweep_pos 2 hc hn (0 + y 0 • axis 0 + y 1 • axis 1) (y 2) (hyi 2) (by
    rw [coords, ey]
    change 0 < eval y f
    rwa [he f])
  have mid := sweep_pos 1 (sweep_cont 2 hc) (sweep_nn 2 hn) (0 + y 0 • axis 0)
    (y 1) (hyi 1) last
  have all := sweep_pos 0 (sweep_cont 1 (sweep_cont 2 hc)) (sweep_nn 1 (sweep_nn 2 hn))
    0 (y 0) (hyi 0) mid
  rw [avg_apply]
  apply div_pos _ (pow_pos Real.two_pi_pos 3)
  simp only [sweep, coords] at all
  exact all

theorem avg_square (f : R) (h : avg (f * f) = 0) : f = 0 := by
  apply eval_ext
  intro x
  rw [map_zero]
  by_contra ne
  have p := avg_pos_of_point (f * f) (fun y => by rw [map_mul]; exact mul_self_nonneg _)
    x (by rw [map_mul]; exact mul_self_pos.mpr ne)
  exact p.ne' h

#print axioms uniform_cell
#print axioms avg_pos_of_point
#print axioms avg_square
end TorusSpace
