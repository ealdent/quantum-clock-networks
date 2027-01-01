import SplitNyquistBand

/-! # An edge branch on the actual odd cutoff sequence -/
noncomputable section
namespace ADM.Split.Dispersion
open SplitLimit Filter Real
open scoped Topology
set_option maxHeartbeats 680000
set_option maxRecDepth 2400

/-- The signed axial frequency m steps inward from the last positive
frequency. Subtraction in ℝ avoids any truncation for small grids. -/
def edge (j m : ℕ) : ℝ := (j : ℝ) + 10 - (m : ℝ)

theorem size_eq (j : ℕ) : W.index j + 1 = 2*j + 21 := by
  unfold W.index
  omega

theorem edge_size (j m : ℕ) :
    edge j m = (((W.index j + 1 : ℕ) : ℝ) - 1) / 2 - (m : ℝ) := by
  rw [size_eq, edge]
  push_cast
  ring

theorem edge_integer (j m : ℕ) : edge j m = ((j : ℤ) + 10 - (m : ℤ) : ℤ) := by
  simp [edge]

theorem edge_eq (j m : ℕ) :
    edge j m = π / mesh (W.index j) - ((m : ℝ) + 1/2) := by
  rw [edge_size, mesh]
  have hp := Real.pi_pos.ne'
  field_simp
  ring

theorem edge_phase (j m : ℕ) :
    edge j m * mesh (W.index j) = π - ((m : ℝ) + 1/2) * mesh (W.index j) := by
  rw [edge_eq, sub_mul, div_mul_cancel₀ _ (mesh_pos _).ne']

theorem edge_top (m : ℕ) : Tendsto (fun j => edge j m) atTop atTop := by
  unfold edge
  simp only [sub_eq_add_neg]
  exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
    tendsto_natCast_atTop_atTop)

theorem edge_band (m : ℕ) :
    ∀ᶠ j in atTop, 0 < edge j m ∧ |edge j m * mesh (W.index j)| < π := by
  filter_upwards [(edge_top m).eventually (eventually_gt_atTop 0)] with j hj
  refine ⟨hj, ?_⟩
  rw [abs_of_pos (mul_pos hj (mesh_pos _)), edge_phase]
  exact sub_lt_self _ (mul_pos (by positivity) (mesh_pos _))

theorem edge_phase_limit (m : ℕ) :
    Tendsto (fun j => edge j m * mesh (W.index j)) atTop (𝓝 π) := by
  simp only [edge_phase]
  simpa only [Function.comp_def, mul_zero, sub_zero] using
    (tendsto_const_nhds (x := π)).sub
      ((mesh_zero.comp W.index_top).const_mul ((m : ℝ) + 1/2))

theorem oldSq_neg (h k : ℝ) : oldSq h (-k) = oldSq h k := by
  rw [oldSq, oldSq, neg_mul, cos_neg, sin_neg, neg_div, neg_sq]

theorem newSq_neg (h k : ℝ) : newSq h (-k) = newSq h k := by
  simp only [newSq, neg_mul, neg_div, sin_neg, cos_neg, mul_neg, neg_sq]

/-- Reflection in the band edge changes the sign of the cosine factor. -/
theorem oldSq_reflect {h : ℝ} (hh : h ≠ 0) (k : ℝ) :
    oldSq h (π/h-k) = (4 + 3*cos (k*h)) * (sin (k*h)/h)^2 := by
  rw [oldSq, sub_mul (π/h) k h, div_mul_cancel₀ _ hh, cos_pi_sub, sin_pi_sub, mul_neg, sub_neg_eq_add]

theorem oldSq_edge (m : ℕ) :
    Tendsto (fun j => oldSq (mesh (W.index j)) (edge j m)) atTop
      (𝓝 (7 * ((m : ℝ) + 1/2)^2)) := by
  let k := (m : ℝ) + 1/2
  have hc := ((tendsto_const_nhds (x := (4 : ℝ))).add
    ((cosine_limit k).const_mul 3)).mul ((centered_limit k).pow 2)
  norm_num at hc
  refine (hc.comp (mesh_punctured.comp W.index_top)).congr fun j => ?_
  rw [edge_eq, oldSq_reflect (mesh_pos _).ne']
  rfl

theorem newSq_edge (m : ℕ) :
    Tendsto (fun j => newSq (mesh (W.index j)) (edge j m)) atTop atTop := by
  apply newSq_escape
  · exact (edge_band m).mono fun _ h => ⟨mesh_pos _, h.2.le⟩
  exact tendsto_atTop_mono (fun _ => le_abs_self _) (edge_top m)

/-- The changed edge frequencies grow at a definite rate, with h² times
their squared frequency tending to 16. -/
theorem newSq_edge_scaled (m : ℕ) :
    Tendsto (fun j => mesh (W.index j)^2 * newSq (mesh (W.index j)) (edge j m)) atTop
      (𝓝 16) := by
  let p (x : ℝ) := (4 - 3 * cos x * cos (x/2)^2) * (2 * sin (x/2))^2
  have hp : Continuous p := by unfold p; fun_prop
  have he : p π = 16 := by norm_num [p, cos_pi_div_two, sin_pi_div_two]
  rw [← he]
  refine ((hp.tendsto π).comp (edge_phase_limit m)).congr fun j => ?_
  change p (edge j m * mesh (W.index j)) = _
  unfold p newSq
  have h := (mesh_pos (W.index j)).ne'
  field_simp

/-- Both conclusions refer to the same diverging sequence of integer modes. -/
theorem edge_comparison (m : ℕ) :
    Tendsto (fun j => edge j m) atTop atTop ∧
    Tendsto (fun j => oldSq (mesh (W.index j)) (edge j m)) atTop
      (𝓝 (7 * ((m : ℝ) + 1/2)^2)) ∧
    Tendsto (fun j => newSq (mesh (W.index j)) (edge j m)) atTop atTop :=
  ⟨edge_top m, oldSq_edge m, newSq_edge m⟩

#print axioms edge
#print axioms size_eq
#print axioms edge_size
#print axioms edge_integer
#print axioms edge_eq
#print axioms edge_phase
#print axioms edge_top
#print axioms edge_band
#print axioms edge_phase_limit
#print axioms oldSq_neg
#print axioms newSq_neg
#print axioms oldSq_reflect
#print axioms oldSq_edge
#print axioms newSq_edge
#print axioms newSq_edge_scaled
#print axioms edge_comparison

end ADM.Split.Dispersion
