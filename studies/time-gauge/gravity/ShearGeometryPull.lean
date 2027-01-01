import ShearGeometryFlow

/-! # The group of metric and scalar pullbacks by smooth shear flows -/
noncomputable section
namespace ADM.Quantum.Shear
open TorusSpace HJ MeasureTheory
attribute [local instance] VolumeLaw.cylinders
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 245000

/-- A full covariant tensor pullback, with no assumptions on the original entries. -/
def tensor (P : Profile) (s : ℝ) (q : Tensor R) : Tensor R :=
  fun i j => move P s (q i j) + extra (shearRate P s) i * move P s (q 0 j) +
    extra (shearRate P s) j * move P s (q i 0) +
    extra (shearRate P s) i * extra (shearRate P s) j * move P s (q 0 0)

theorem tensor_symm (P : Profile) (s : ℝ) {q : Tensor R} (h : Sym q) :
    Sym (tensor P s q) := by
  intro i j
  rw [tensor,tensor,h i j,h 0 i,h 0 j]
  ring

theorem tensor_zero (P : Profile) (q : Tensor R) : tensor P 0 q = q := by
  funext i j
  simp [tensor,rate_zero,extra,move_zero]

theorem tensor_add (P : Profile) (s t : ℝ) (q : Tensor R) :
    tensor P s (tensor P t q) = tensor P (s+t) q := by
  funext i j
  simp only [tensor,map_add,move_mul,move_add,move_extra,extra_zero,rate_add,extra_add,
    zero_mul,mul_zero,add_zero]
  ring

theorem tensor_entry (P : Profile) (s : ℝ) (q : Tensor R) :
    tensor P s q 0 0 = move P s (q 0 0) := by simp [tensor]

theorem tensor_ratio_entry (P : Profile) (s : ℝ) (q : Tensor R) :
    tensor P s q 0 2 = move P s (q 0 2) + shearRate P s * move P s (q 0 0) := by
  simp [tensor,extra]

theorem tensor_minor (P : Profile) (s : ℝ) (q : Tensor R) :
    minor₂ (tensor P s q) = move P s (minor₂ q) := by
  simp [minor₂,tensor,extra,move_mul]

theorem tensor_det (P : Profile) (s : ℝ) (q : Tensor R) :
    det (tensor P s q) = move P s (det q) := by
  simp [det,tensor,extra,move_mul]
  ring

theorem tensor_admissible (P : Profile) (s : ℝ) {q : Tensor R} (h : Admissible q) :
    Admissible (tensor P s q) := by
  refine ⟨tensor_symm P s h.1,?_,?_,?_⟩
  · intro x
    rw [tensor_entry,move_eval]
    exact h.2.1 _
  · intro x
    rw [tensor_minor,move_eval]
    exact h.2.2.1 _
  · intro x
    rw [tensor_det,move_eval]
    exact h.2.2.2 _

def pull (P : Profile) (s : ℝ) (z : Q) : Q :=
  config (tensor P s (g z).q) (move P s (phi z)) (tensor_admissible P s (admissible z))

theorem pull_q (P : Profile) (s : ℝ) (z : Q) : (g (pull P s z)).q = tensor P s (g z).q := rfl

theorem pull_phi (P : Profile) (s : ℝ) (z : Q) : phi (pull P s z) = move P s (phi z) := rfl

theorem pull_zero (P : Profile) (z : Q) : pull P 0 z = z := by
  apply Subtype.ext
  rw [← data_eq (pull P 0 z),pull_q,tensor_zero,pull_phi,move_zero,data_eq]

theorem pull_add (P : Profile) (s t : ℝ) (z : Q) :
    pull P s (pull P t z) = pull P (s+t) z := by
  apply Subtype.ext
  rw [← data_eq (pull P s _),← data_eq (pull P (s+t) _)]
  simp only [pull_q,tensor_add,pull_phi,move_add]

theorem pull_inverse (P : Profile) (s : ℝ) (z : Q) : pull P (-s) (pull P s z) = z := by
  rw [pull_add,neg_add_cancel,pull_zero]

theorem measurable_pull (P : Profile) (s : ℝ) : Measurable (pull P s) := by
  have he : Measurable (VolumeLaw.coordinates ∘ pull P s) := by
    rw [measurable_pi_iff]
    intro j
    rw [measurable_pi_iff]
    intro x
    cases j with
    | none =>
      change Measurable (fun z => eval x (phi (pull P s z)))
      simp only [pull_phi,move_eval]
      exact VolumeLaw.coordinates_measurable none _
    | some ij =>
      change Measurable (fun z => eval x ((g (pull P s z)).q ij.1 ij.2))
      simp only [pull_q,tensor,map_mul,map_add,move_eval]
      have h (i j : I) := VolumeLaw.component_measurable i j (flow P s x)
      exact (((h _ _).add (measurable_const.mul (h 0 _))).add
        (measurable_const.mul (h _ 0))).add (measurable_const.mul (h 0 0))
  rw [measurable_iff_comap_le] at he ⊢
  change ((inferInstance : MeasurableSpace (J → Point → ℝ)).comap VolumeLaw.coordinates).comap _ ≤ _
  rwa [MeasurableSpace.comap_comp]

theorem pull_volume (P : Profile) (s : ℝ) (z : Q) :
    (g (pull P s z)).v = move P s (g z).v := by
  have h := g_square (pull P s z)
  rw [pull_q,tensor_det,← g_square,move_mul] at h
  apply eval_ext
  intro x
  apply (sq_eq_sq₀ (g_positive _ _).le (by rw [move_eval]; exact (g_positive z _).le)).mp
  rw [sq,sq,← map_mul,← map_mul,h]

/-- The coordinate expression evaluates the original metric at the two
transported basis vectors proved in basis_deriv. -/
private theorem axis_combination (i : I) (r : ℝ) (F : I → ℝ) :
    ∑ k, (axis i + r • axis 0) k * F k = F i + r * F 0 := by
  simp [axis,add_mul,Finset.sum_add_distrib,ite_mul,mul_ite]

theorem pull_metric (P : Profile) (s : ℝ) (z : Q) (x : Point) (i j : I) :
    eval x ((g (pull P s z)).q i j) =
      ∑ k, (axis i + eval x (extra (shearRate P s) i) • axis 0) k *
        ∑ l, (axis j + eval x (extra (shearRate P s) j) • axis 0) l *
          eval (flow P s x) ((g z).q k l) := by
  simp only [axis_combination,pull_q,tensor,map_add,map_mul,move_eval]
  ring

#print axioms pull_metric
#print axioms tensor_admissible
#print axioms pull_add
#print axioms pull_inverse
#print axioms measurable_pull
#print axioms pull_volume
end ADM.Quantum.Shear
