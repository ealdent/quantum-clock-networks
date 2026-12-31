import SignalInfo.Extension.GoldenContact
import SignalInfo.Extension.Deficiency

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {E : Type} [Fintype E] [DecidableEq E]

theorem intertwineExp {F : Type} [Fintype F] [DecidableEq F]
    {T : CMat E} {H : CMat F} {J : Matrix E F ℂ} (h : T * J = J * H) :
    exp ℝ T * J = J * exp ℝ H := by
  have r (m : ℕ) : T^m * J = J * H^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,pow_succ,Matrix.mul_assoc,h,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
  let f : CMat E →+ Matrix E F ℂ := AddMonoidHom.mk' (fun X => X * J)
    (fun _ _ => Matrix.add_mul _ _ _)
  let g : CMat F →+ Matrix E F ℂ := AddMonoidHom.mk' (fun X => J * X)
    (fun _ _ => Matrix.mul_add _ _ _)
  have u := (expSeries_hasSum_exp (𝕂 := ℝ) T).map f
    (show Continuous (fun X : CMat E => X*J) from continuous_id.matrix_mul continuous_const)
  have v := (expSeries_hasSum_exp (𝕂 := ℝ) H).map g
    (show Continuous (fun X : CMat F => J*X) from continuous_const.matrix_mul continuous_id)
  apply u.unique
  convert v using 1
  funext m
  change (expSeries ℝ (CMat E) m (fun _ => T)) * J =
    J * (expSeries ℝ (CMat F) m (fun _ => H))
  rw [expSeries_apply_eq,expSeries_apply_eq,Matrix.smul_mul,Matrix.mul_smul,r]

abbrev Live (q : E → ℝ) := {i // q i ≠ 0}

def supportLog (q : E → ℝ) : CMat (Live q) := D fun i => Real.log (q i.val)

omit [Fintype E] in
theorem supportLogHerm (q : E → ℝ) : (supportLog q).IsHermitian := ds _

theorem restrictEntry (q : E → ℝ) (T : CMat E) (i j : Live q) :
    restrictQ q T i j = T i.val j.val := by
  simp [restrictQ,includeQ,Matrix.mul_apply]

theorem restrictSum (q : E → ℝ) (T : CMat E) :
    restrictQ q (T + D (Real.log ∘ q)) = restrictQ q T + supportLog q := by
  ext i j
  simp only [restrictEntry,Matrix.add_apply,supportLog,D,diagonal_apply,Function.comp_apply,
    Subtype.val_inj]

theorem restrictSelfAdjoint (q : E → ℝ) {T : CMat E} (h : T.IsHermitian) :
    (restrictQ q T).IsHermitian := by
  ext i j
  rw [conjTranspose_apply,restrictEntry,restrictEntry,h.apply]

theorem expRef (q : E → ℝ) (p : ∀ j, 0 ≤ q j) :
    exp ℝ (supportLog q) = restrictQ q (D q) := by
  ext i j
  rw [supportLog,exponential,restrictEntry]
  simp only [D,diagonal_apply,Subtype.val_inj,Real.exp_log ((p _).lt_of_ne i.property.symm)]

theorem paddedRef (q : E → ℝ) (p : ∀ j, 0 ≤ q j) :
    includeQ q * exp ℝ (supportLog q) * (includeQ q)ᴴ = D q := by
  have a : (D q).PosSemidef := posSemidef_diagonal_iff.mpr fun i => by
    exact Complex.nonneg_iff.mpr ⟨p i,rfl⟩
  rw [expRef q p]
  exact (supported a q (fun i e => by simp [D,e])).symm

theorem stableRestriction (q : E → ℝ) (T : CMat E)
    (h : ∀ i j, q i = 0 → q j ≠ 0 → T i j = 0) :
    T * includeQ q = includeQ q * restrictQ q T := by
  ext i j
  by_cases b : q i = 0
  · have z (l : Live q) : i ≠ l.val := fun e => l.property (e ▸ b)
    simp [Matrix.mul_apply,includeQ,z,h i _ b j.property]
  have z (l : Live q) : i = l.val ↔ (⟨i,b⟩ : Live q) = l :=
    ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  simp [Matrix.mul_apply,includeQ,z,restrictEntry]

end SignalRead.Extension
