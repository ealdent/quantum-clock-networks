import VectorWardBase

/-!
# Covariant tensor tests of any finite rank

Every slot aligned with the shift axis adds one to its effective density
weight. No permutation symmetry between slots is needed. Each component
is tested only against itself at different smearings.
-/
noncomputable section
namespace ADM.Quantum.VectorWard
open TorusSpace DensityCov TensorWard
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 205000
set_option maxHeartbeats 1000000

variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}
  (w : ℝ) (T : (Fin n → Fin 3) → R → V)
  (D : (Fin 3 → R) → Module.End ℂ V) (J : V →ₗ[ℂ] E)
  (ha : ∀ I f g, T I (f+g) = T I f + T I g)
  (hc : ∀ I (r : ℝ) f, T I (r • f) = (r : ℂ) • T I f)
  (hd : ∀ X I f M g, ⟪J (D X (T I f)),J (T M g)⟫_ℂ =
    ⟪J (T I f),J (D X (T M g))⟫_ℂ)

def multiplicity (I : Fin n → Fin 3) (k : Fin 3) : ℝ :=
  ∑ t, if I t = k then (1:ℝ) else 0

theorem multiplicity_nonneg (I : Fin n → Fin 3) (k : Fin 3) :
    0 ≤ multiplicity I k :=
  Finset.sum_nonneg fun t _ => by split <;> norm_num

theorem multiplicity_self (I : Fin n → Fin 3) (t : Fin n) : 1 ≤ multiplicity I (I t) := by
  have h := Finset.single_le_sum (f := fun u => if I u = I t then (1:ℝ) else 0)
    (fun u _ => by dsimp only; split <;> norm_num) (Finset.mem_univ t)
  simpa only [multiplicity,ite_true] using h

include ha hc in
theorem rank_axis (I : Fin n → Fin 3) (k : Fin 3) {a : R} (hx : Axial k a) (f : R) :
    T I (chart.dir (along k a) f + w • (chart.div (along k a) * f)) +
      (∑ t, ∑ j, T (Function.update I t j) (f * chart.d j (along k a (I t)))) =
    T I (ρ (w + multiplicity I k) k a f) := by
  have hz (M) : T M 0 = 0 := by simpa using hc M 0 0
  have e (t : Fin n) : ∑ j, T (Function.update I t j) (f * chart.d j (along k a (I t))) =
      Complex.ofReal (if I t = k then 1 else 0) • T I (chart.d k a*f) := by
    rw [Finset.sum_eq_single k]
    · by_cases h : I t = k
      · rw [along,if_pos h,if_pos h,← h,Function.update_eq_self]
        simp [h,mul_comm f]
      · simp [along,h,hz]
    · intro j _ hj
      have d : chart.d j (along k a (I t)) = 0 := by
        by_cases h : I t = k <;> simp [along,h,hx j hj]
      rw [d,mul_zero,hz]
    · simp
  simp only [e,along_dir,along_div]
  rw [← Finset.sum_smul,← Complex.ofReal_sum,← hc,← ha,ρ,add_smul,add_assoc]
  rfl

variable (hr : ∀ X I f, J (D X (T I f)) = Complex.I • J
    (T I (chart.dir X f + w • (chart.div X * f)) +
      ∑ t, ∑ k, T (Function.update I t k) (f * chart.d k (X (I t)))))

include ha hc hd hr in
/-- Applicable even at negative weights when a component has a
nonexceptional effective weight along some axis. -/
theorem by_axis (I : Fin n → Fin 3) (k : Fin 3)
    (hz : w + multiplicity I k ≠ 0) (hh : w + multiplicity I k ≠ 1/2)
    (ho : w + multiplicity I k ≠ 1) (f : R) : J (T I f) = 0 := by
  apply component_mod (T I) D J (ha I) (hc I) k (w + multiplicity I k) hz hh ho
  · exact fun h _ x y => hd (along k h) I x I y
  · intro h hh x
    rw [hr,rank_axis w T ha hc I k hh]

include ha hc hd hr in
/-- A positive test weight suffices whenever there is at least one index. -/
theorem rank_positive (hw : 0 < w) (t : Fin n) (I : Fin n → Fin 3) (f : R) :
    J (T I f) = 0 := by
  have h := multiplicity_self I t
  exact by_axis w T D J ha hc hd hr I (I t) (by linarith) (by linarith) (by linarith) f

/-- For w > 1 even rank zero is covered. -/
theorem rank_mod (w : ℝ) (hw : 1 < w) (T : (Fin n → Fin 3) → R → V)
    (D : (Fin 3 → R) → Module.End ℂ V) (J : V →ₗ[ℂ] E)
    (ha : ∀ I f g, T I (f+g) = T I f + T I g)
    (hc : ∀ I (r : ℝ) f, T I (r • f) = (r : ℂ) • T I f)
    (hd : ∀ X I f M g, ⟪J (D X (T I f)),J (T M g)⟫_ℂ =
      ⟪J (T I f),J (D X (T M g))⟫_ℂ)
    (hr : ∀ X I f, J (D X (T I f)) = Complex.I • J
      (T I (chart.dir X f + w • (chart.div X * f)) +
        ∑ t, ∑ k, T (Function.update I t k) (f * chart.d k (X (I t)))))
    (I : Fin n → Fin 3) (f : R) : J (T I f) = 0 := by
  have h := multiplicity_nonneg I 0
  exact by_axis w T D J ha hc hd hr I 0 (by linarith) (by linarith) (by linarith) f

theorem rank (w : ℝ) (hw : 1 < w) (T : (Fin n → Fin 3) → R → V)
    (D : (Fin 3 → R) → Module.End ℂ V) (J : V →ₗ[ℂ] E)
    (ha : ∀ I f g, T I (f+g) = T I f + T I g)
    (hc : ∀ I (r : ℝ) f, T I (r • f) = (r : ℂ) • T I f)
    (hd : ∀ X I f M g, ⟪J (D X (T I f)),J (T M g)⟫_ℂ =
      ⟪J (T I f),J (D X (T M g))⟫_ℂ)
    (hr : ∀ X I f, D X (T I f) = Complex.I •
      (T I (chart.dir X f + w • (chart.div X * f)) +
        ∑ t, ∑ k, T (Function.update I t k) (f * chart.d k (X (I t)))))
    (I : Fin n → Fin 3) (f : R) : J (T I f) = 0 :=
  rank_mod w hw T D J ha hc hd (by intro X M x; rw [hr,map_smul]) I f

#print axioms rank_axis
#print axioms by_axis
#print axioms rank_positive
#print axioms rank_mod
#print axioms rank
end ADM.Quantum.VectorWard
