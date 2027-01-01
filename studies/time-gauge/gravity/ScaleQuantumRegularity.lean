import ScaleQuantumEvolution

/-! # Operator derivatives and joint regularity

The matrix ODE holds in operator norm. The action is jointly C¹ in
the target time, source time and initial vector. For higher regularity
one only needs the corresponding entry germs at the two endpoints.
-/
noncomputable section

namespace ADM.Quantum.ScaleQuantum
open Set Filter ComplexConjugate
open scoped Topology ContDiff InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : ℝ → ι → ι → ℂ} {J K : Set ℝ} {κ s t : ℝ}
variable {ψ φ : ℝ → State ι}

/-- Read the inverse matrix-to-operator equivalence in the standard basis. -/
theorem entries_apply (T : State ι →L[ℂ] State ι) (i j : ι) :
    hamiltonian.symm T i j = T (ket j) i := by
  rw [← hamiltonian_ket (hamiltonian.symm T) i j, LinearEquiv.apply_symm_apply]

/-- In finite dimension the column equations give an operator-norm derivative. -/
theorem hasDerivAt_of_columns {F : ℝ → State ι →L[ℂ] State ι} {D : State ι →L[ℂ] State ι}
    (hd : ∀ j, HasDerivAt (fun u => F u (ket j)) (D (ket j)) t) : HasDerivAt F D t := by
  have h : HasDerivAt (fun u => hamiltonian.symm (F u)) (hamiltonian.symm D) t := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    simp only [entries_apply]
    exact hasDerivAt_coordinates.mp (hd j) i
  let L := (hamiltonian (ι := ι)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have e : HasDerivAt (fun u => hamiltonian (hamiltonian.symm (F u)))
      (hamiltonian (hamiltonian.symm D)) t := L.hasFDerivAt.comp_hasDerivAt t h
  simpa only [LinearEquiv.apply_symm_apply] using e

/-- Bootstrap from the local derivative equation, one finite order at a time. -/
private theorem bootstrap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hJ : J ∈ 𝓝 t) (hd : ∀ u ∈ J, HasDerivAt f (g u) u) (n : ℕ)
    (hstep : ∀ m : ℕ, m < n → ContDiffAt ℝ m f t → ContDiffAt ℝ m g t) :
    ContDiffAt ℝ n f t := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨J, hJ, fun u hu => (hd u hu).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun u => (1 : ℝ →L[ℝ] ℝ).smulRight (g u), ⟨J, hJ,
      fun u hu => (hd u hu).hasFDerivAt⟩, ?_⟩
    exact contDiffAt_const.smulRight (hstep n (Nat.lt_succ_self n)
      (ih fun m hm => hstep m (Nat.lt_succ_of_lt hm)))

namespace Window
variable (W : Window H J) (κ : ℝ)

/-- U as a curve in the normed algebra of operators. -/
def op (t s : ℝ) : State ι →L[ℂ] State ι :=
  (W.U κ t s).toLinearIsometry.toContinuousLinearMap

theorem op_apply (t s : ℝ) (x : State ι) : W.op κ t s x = W.U κ t s x := rfl

theorem op_hasDerivAt (hs : s ∈ J) (ht : t ∈ J) :
    HasDerivAt (fun u => W.op κ u s) (generator κ (H t) * W.op κ t s) t :=
  hasDerivAt_of_columns fun j => W.hasDerivAt κ hs ht (ket j)

theorem op_source_hasDerivAt (hs : s ∈ J) (ht : t ∈ J) :
    HasDerivAt (fun u => W.op κ t u) (-(W.op κ t s * generator κ (H s))) s :=
  hasDerivAt_of_columns fun j => W.source_hasDerivAt κ hs ht (ket j)

/-- Arbitrary finite regularity at both endpoints, with one time
derivative gained relative to the generator. -/
private theorem joint (hs : s ∈ J) (ht : t ∈ J) (x : State ι) (n : ℕ)
    (h₁ : ∀ m : ℕ, m < n → ContDiffAt ℝ m (fun u => generator κ (H u)) t)
    (h₂ : ∀ m : ℕ, m < n → ContDiffAt ℝ m (fun u => generator κ (H u)) s) :
    ContDiffAt ℝ n (fun z : ℝ × ℝ × State ι => W.U κ z.1 z.2.1 z.2.2) (t, s, x) := by
  have hf : ContDiffAt ℝ n (fun u => W.op κ u s) t :=
    bootstrap (W.isOpen.mem_nhds ht) (fun _ hu => W.op_hasDerivAt κ hs hu) n
      fun m hm h => (h₁ m hm).mul h
  have hg : ContDiffAt ℝ n (fun u => W.op κ s u) s :=
    bootstrap (W.isOpen.mem_nhds hs) (fun _ hu => W.op_source_hasDerivAt κ hu hs) n
      fun m hm h => (h.mul (h₂ m hm)).neg
  have hid : ContDiffAt ℝ n id (t, s, x) := contDiffAt_id
  have hop := (hf.comp (t, s, x) hid.fst).mul (hg.comp (t, s, x) hid.snd.fst)
  let L := ContinuousLinearMap.restrictScalarsL ℂ (State ι) (State ι) ℝ ℝ
  apply ((L.contDiff.comp_contDiffAt (t, s, x) hop).clm_apply hid.snd.snd).congr_of_eventuallyEq
  filter_upwards [hid.fst.continuousAt.eventually_mem (W.isOpen.mem_nhds ht),
    hid.snd.fst.continuousAt.eventually_mem (W.isOpen.mem_nhds hs)] with z hzt hzs
  exact (W.cocycle κ hzs hs hzt z.2.2).symm

/-- Joint continuous differentiability for arbitrary initial data. -/
theorem joint_C1 :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ × State ι => W.U κ z.1 z.2.1 z.2.2)
      (J ×ˢ J ×ˢ univ) := by
  have hc (u : ℝ) (hu : u ∈ J) (m : ℕ) (hm : m < 1) :
      ContDiffAt ℝ m (fun v => generator κ (H v)) u := by
    rw [Nat.lt_one_iff.mp hm, Nat.cast_zero, contDiffAt_zero]
    exact ⟨J, W.isOpen.mem_nhds hu, W.continuous_generator κ⟩
  rintro ⟨t, s, x⟩ ⟨ht, hs, _⟩
  simpa only [Nat.cast_one] using
    (W.joint κ hs ht x 1 (hc t ht) (hc s hs)).contDiffWithinAt (s := J ×ˢ J ×ˢ univ)

/-- Smoothness is a germ statement. No common open neighborhood of
infinite-order entry smoothness is assumed. -/
theorem joint_smoothAt (hs : s ∈ J) (ht : t ∈ J) (x : State ι)
    (hS : ∀ i j, ContDiffAt ℝ ∞ (fun u => H u i j) s)
    (hT : ∀ i j, ContDiffAt ℝ ∞ (fun u => H u i j) t) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × State ι => W.U κ z.1 z.2.1 z.2.2) (t, s, x) := by
  have hc (u : ℝ) (h : ∀ i j, ContDiffAt ℝ ∞ (fun v => H v i j) u) :
      ContDiffAt ℝ ∞ (fun v => generator κ (H v)) u := by
    have hH : ContDiffAt ℝ ∞ H u := contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (h i)
    let L := (hamiltonian (ι := ι)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    exact (L.contDiff.comp_contDiffAt u hH).const_smul (-Complex.I * (κ : ℂ))
  exact contDiffAt_infty.mpr fun n => W.joint κ hs ht x n
    (fun m _ => contDiffAt_infty.mp (hc t hT) m)
    (fun m _ => contDiffAt_infty.mp (hc s hS) m)

end Window
#print axioms Window.op_hasDerivAt
#print axioms Window.op_source_hasDerivAt
#print axioms Window.joint_C1
#print axioms Window.joint_smoothAt
end ADM.Quantum.ScaleQuantum
