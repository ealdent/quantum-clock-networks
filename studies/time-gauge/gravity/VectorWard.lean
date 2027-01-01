import VectorWardRank

/-!
# Vector labels cannot survive a spatially symmetric realization

At positive weights the shift axis parallel to the label suffices.
A negative weight is detected on a transverse axis. Weight zero uses
two transverse directions to rule out every positive pairing.
-/
noncomputable section
namespace ADM.Quantum.VectorWard
open TorusSpace DensityCov
open TensorWard (along along_dir along_div Axial)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 205000
set_option maxHeartbeats 1000000

variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (w : ℝ) (T : Fin 3 → R → V)
  (D : (Fin 3 → R) → Module.End ℂ V) (J : V →ₗ[ℂ] E)
  (ha : ∀ i f g, T i (f+g) = T i f + T i g)
  (hc : ∀ i (r : ℝ) f, T i (r • f) = (r : ℂ) • T i f)
  (hd : ∀ X i f m g, ⟪J (D X (T i f)),J (T m g)⟫_ℂ =
    ⟪J (T i f),J (D X (T m g))⟫_ℂ)
  (hr : ∀ X i f, J (D X (T i f)) = Complex.I • J
    (T i (chart.dir X f + w • (chart.div X * f)) + ∑ k, T k (f * chart.d k (X i))))

include hc hr in
private theorem transverse (i k : Fin 3) (h : i ≠ k) (a f : R) :
    J (D (along k a) (T i f)) = Complex.I • J (T i (ρ w k a f)) := by
  have hz (j) : T j 0 = 0 := by simpa using hc j 0 0
  rw [hr,along_dir,along_div]
  simp only [along,if_neg h,map_zero,mul_zero,hz,Finset.sum_const_zero,add_zero,ρ]

include ha hc hr in
private theorem parallel (i : Fin 3) {a : R} (h : Axial i a) (f : R) :
    J (D (along i a) (T i f)) = Complex.I • J (T i (ρ (w+1) i a f)) := by
  have hz (j) : T j 0 = 0 := by simpa using hc j 0 0
  rw [hr,along_dir,along_div,Finset.sum_eq_single i]
  · rw [along,if_pos rfl,← ha,ρ,add_smul,one_smul,add_assoc,mul_comm f]
  · intro j _ hj
    rw [along,if_pos rfl,h j hj,mul_zero,hz]
  · simp

include ha hc hd hr in
/-- All real exterior weights. Covariance is required only after J. -/
theorem vanish_mod (i : Fin 3) (f : R) : J (T i f) = 0 := by
  have h : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by fin_cases i <;> decide
  obtain ⟨j,k,hj,hk,hjk⟩ := h
  rcases lt_trichotomy w 0 with hw | hw | hw
  · exact component_mod (T i) D J (ha i) (hc i) j w (by linarith) (by linarith)
      (by linarith) (fun a _ x y => hd (along j a) i x i y)
      (fun a _ => transverse w T D J hc hr i j hj a) f
  · subst w
    apply transverse_mod (T i) D J (ha i) (hc i) j k hjk (fun X x y => hd X i x i y)
    rintro l (rfl | rfl)
    · exact transverse 0 T D J hc hr i _ hj
    · exact transverse 0 T D J hc hr i _ hk
  · exact component_mod (T i) D J (ha i) (hc i) i (w+1) (by linarith) (by linarith)
      (by linarith) (fun a _ x y => hd (along i a) i x i y)
      (fun _ hx => parallel w T D J ha hc hr i hx) f

include ha hc hd in
theorem vanish
    (hr : ∀ X i f, D X (T i f) = Complex.I •
      (T i (chart.dir X f + w • (chart.div X * f)) + ∑ k, T k (f * chart.d k (X i))))
    (i : Fin 3) (f : R) : J (T i f) = 0 :=
  vanish_mod w T D J ha hc hd (by intro X j g; rw [hr,map_smul]) i f

#print axioms vanish_mod
#print axioms vanish
end ADM.Quantum.VectorWard
