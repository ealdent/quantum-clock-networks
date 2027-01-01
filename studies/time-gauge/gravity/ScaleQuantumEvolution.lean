import ScaleQuantumPhysical

/-! # The exact two-time propagator

Time arguments of U are ordered as U(target, source). On the window
transport is inverse evaluation at the source followed by evaluation at
the target. The identity extension off the window is just a convention
for using ordinary HasDerivAt on its open interior.
-/
noncomputable section

namespace ADM.Quantum.ScaleQuantum
open Set Filter ComplexConjugate
open scoped Topology ContDiff InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : ℝ → ι → ι → ℂ} {J K : Set ℝ} {κ s t : ℝ}
variable {ψ φ : ℝ → State ι}

/-- A fixed coordinate preparation and the corresponding rank-one test. -/
def ket (i : ι) : State ι := EuclideanSpace.single i 1

omit [Fintype ι] in
theorem ket_apply (i j : ι) : ket i j = if j = i then 1 else 0 :=
  EuclideanSpace.single_apply i 1 j

theorem norm_ket (i : ι) : ‖ket i‖ = 1 := by simp [ket]

theorem inner_ket (i : ι) (x : State ι) : ⟪ket i, x⟫_ℂ = x i := by
  rw [ket, EuclideanSpace.inner_single_left, map_one, one_mul]

theorem hamiltonian_ket (A : ι → ι → ℂ) (i j : ι) : hamiltonian A (ket j) i = A i j := by
  simp [hamiltonian_apply, ket_apply]

theorem generator_ket (κ : ℝ) (A : ι → ι → ℂ) (i j : ι) :
    generator κ A (ket j) i = -Complex.I * (κ : ℂ) * A i j := by
  simp [generator_apply, ket_apply]

namespace Window
variable (W : Window H J) (κ : ℝ) {u : ℝ}

open Classical in
/-- The unitary propagator. Dynamics is asserted for times in J. -/
def U (t s : ℝ) : State ι ≃ₗᵢ[ℂ] State ι :=
  if hs : s ∈ J then
    if ht : t ∈ J then (W.eval κ hs).symm.trans (W.eval κ ht)
    else LinearIsometryEquiv.refl ℂ _
  else LinearIsometryEquiv.refl ℂ _

theorem U_apply (hs : s ∈ J) (ht : t ∈ J) (x : State ι) :
    W.U κ t s x = W.eval κ ht ((W.eval κ hs).symm x) := by
  rw [U, dif_pos hs, dif_pos ht, LinearIsometryEquiv.trans_apply]

theorem U_self (hs : s ∈ J) (x : State ι) : W.U κ s s x = x := by
  rw [W.U_apply κ hs hs, LinearIsometryEquiv.apply_symm_apply]

theorem cocycle (hs : s ∈ J) (ht : t ∈ J) (hu : u ∈ J) (x : State ι) :
    W.U κ u t (W.U κ t s x) = W.U κ u s x := by
  rw [W.U_apply κ ht hu, W.U_apply κ hs ht, W.U_apply κ hs hu,
    LinearIsometryEquiv.symm_apply_apply]

theorem U_inverse (hs : s ∈ J) (ht : t ∈ J) (x : State ι) :
    W.U κ s t (W.U κ t s x) = x := by
  rw [W.cocycle κ hs ht hs, W.U_self κ hs]

theorem U_symm (hs : s ∈ J) (ht : t ∈ J) : (W.U κ t s).symm = W.U κ s t := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (W.U κ t s).injective
  rw [LinearIsometryEquiv.apply_symm_apply, W.U_inverse κ ht hs]

theorem U_adjoint (hs : s ∈ J) (ht : t ∈ J) (x y : State ι) :
    ⟪y, W.U κ t s x⟫_ℂ = ⟪W.U κ s t y, x⟫_ℂ := by
  rw [← (W.U κ s t).inner_map_map y (W.U κ t s x), W.U_inverse κ hs ht]

theorem U_eval (hs : s ∈ J) (ht : t ∈ J) (f : W.Physical κ) :
    W.U κ t s (f s) = f t := by
  rw [W.U_apply κ hs ht, ← W.eval_apply κ hs f, LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem solves (hs : s ∈ J) (x : State ι) : Solves κ H J (fun t => W.U κ t s x) :=
  ((W.eval κ hs).symm x).solves.congr W.isOpen fun _ ht => W.U_apply κ hs ht x

theorem hasDerivAt (hs : s ∈ J) (ht : t ∈ J) (x : State ι) :
    HasDerivAt (fun u => W.U κ u s x) (generator κ (H t) (W.U κ t s x)) t :=
  W.solves κ hs x t ht

theorem coordinate (hs : s ∈ J) (ht : t ∈ J) (x : State ι) (i : ι) :
    HasDerivAt (fun u => W.U κ u s x i)
      (-Complex.I * (κ : ℂ) * ∑ j, H t i j * W.U κ t s x j) t :=
  solves_iff_coordinates.mp (W.solves κ hs x) t ht i

theorem schrodinger (hs : s ∈ J) (ht : t ∈ J) (x : State ι) (i : ι) :
    Complex.I * deriv (fun u => W.U κ u s x i) t =
      (κ : ℂ) * ∑ j, H t i j * W.U κ t s x j := by
  rw [(W.coordinate κ hs ht x i).deriv, ← mul_assoc, ← mul_assoc, mul_neg,
    Complex.I_mul_I, neg_neg, one_mul]

/-- All solutions arise from U. -/
theorem U_of_solves (h : Solves κ H J ψ) (hs : s ∈ J) (ht : t ∈ J) :
    W.U κ t s (ψ s) = ψ t :=
  W.unique (W.solves κ hs (ψ s)) h hs (W.U_self κ hs _) ht

theorem solves_iff_U (hs : s ∈ J) :
    Solves κ H J ψ ↔ ∀ t ∈ J, W.U κ t s (ψ s) = ψ t := by
  exact ⟨fun h _ ht => W.U_of_solves κ h hs ht,
    fun h => (W.solves κ hs (ψ s)).congr W.isOpen fun _ ht => (h _ ht).symm⟩

/-- The backward equation follows by differentiating the adjoint pairing.
The Hamiltonian acts on the initial vector *before* transport. -/
theorem source_hasDerivAt (hs : s ∈ J) (ht : t ∈ J) (x : State ι) :
    HasDerivAt (fun u => W.U κ t u x) (-(W.U κ t s (generator κ (H s) x))) s := by
  apply hasDerivAt_coordinates.mpr
  intro i
  have hd := (W.hasDerivAt κ ht hs (ket i)).inner ℂ (hasDerivAt_const s x)
  rw [inner_zero_right, zero_add] at hd
  have hskew := generator_skew κ (W.hermitian s hs) (W.U κ s t (ket i)) x
  rw [← W.U_adjoint κ hs ht, inner_ket] at hskew
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [W.isOpen.eventually_mem hs] with u hu
    rw [← W.U_adjoint κ hu ht, inner_ket]
  · exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hskew)

/-- Propagation agrees on any smaller interval where the entries agree. -/
theorem U_agree {G : ℝ → ι → ι → ℂ} (V : Window G K) (hsub : K ⊆ J)
    (he : EqOn H G K) (hs : s ∈ K) (ht : t ∈ K) (x : State ι) :
    W.U κ t s x = V.U κ t s x := by
  have h : Solves κ G K (fun u => W.U κ u s x) := by
    intro u hu
    rw [← he hu]
    exact W.hasDerivAt κ (hsub hs) (hsub hu) x
  exact V.unique h (V.solves κ hs x) hs ((W.U_self κ (hsub hs) x).trans
    (V.U_self κ hs x).symm) ht

end Window
#print axioms Window.U
#print axioms Window.cocycle
#print axioms Window.schrodinger
#print axioms Window.solves_iff_U
#print axioms Window.source_hasDerivAt
#print axioms Window.U_agree
end ADM.Quantum.ScaleQuantum
