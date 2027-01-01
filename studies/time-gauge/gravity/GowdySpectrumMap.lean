import GowdySpectrumSplit

/-!
# Bounded coherent contractions

Vacuum readout after a split is a symmetric contraction `D n`. Its
square `B n` has a Gram kernel that directly supports one- and two-particle
insertions in the complementary port.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum.Regular
open MeasureTheory Weyl Physical Renorm Product Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


theorem test_inner {x y : Sector}
    (h : ∀ w, ⟪gen w,x⟫_ℂ = ⟪gen w,y⟫_ℂ) : x = y := by
  apply ext_inner_left ℂ
  intro z
  exact gen_induction (P := fun a => ⟪a,x⟫_ℂ = ⟪a,y⟫_ℂ) z
    (isClosed_eq (by fun_prop) (by fun_prop)) h (by simp)
    (fun a b ha hb => by dsimp only at *; rw [inner_add_left,inner_add_left,ha,hb])
    (fun c a ha => by dsimp only at *; rw [inner_smul_left,inner_smul_left,ha])

theorem read_exists (n : ℕ) (f : Sector) :
    ∃ T : Sector →L[ℂ] Sector, (∀ w, T (gen w) = ⟪f,env n w⟫_ℂ • sys n w) ∧
      ∀ x, ‖T x‖ ≤ ‖f‖ * ‖x‖ :=
  extend_of_bound (readout (env n) (sys n) f) ‖f‖ (readout_bound (gen_split n) f)

def read (n : ℕ) (f : Sector) : Sector →L[ℂ] Sector := (read_exists n f).choose

theorem read_gen (n : ℕ) (f : Sector) (w : Modes) :
    read n f (gen w) = ⟪f,env n w⟫_ℂ • sys n w := (read_exists n f).choose_spec.1 w

theorem read_bound (n : ℕ) (f x : Sector) :
    ‖read n f x‖ ≤ ‖f‖ * ‖x‖ := (read_exists n f).choose_spec.2 x

def D (n : ℕ) := read n (gen rest)

def B (n : ℕ) := (D n).comp (D n)

theorem D_gen (n : ℕ) (w : Modes) : D n (gen w) = ⟪gen rest,env n w⟫_ℂ • sys n w :=
  read_gen _ _ _

theorem D_symm_gen (n : ℕ) (w z : Modes) : ⟪gen w,D n (gen z)⟫_ℂ =
    ⟪D n (gen w),gen z⟫_ℂ := by
  rw [D_gen,D_gen,inner_smul_right,inner_smul_left,inner_conj_symm,gen_exchange]

theorem D_symm (n : ℕ) (x y : Sector) : ⟪x,D n y⟫_ℂ = ⟪D n x,y⟫_ℂ := by
  have he (w : Modes) : (ContinuousLinearMap.adjoint (D n)) (gen w) = D n (gen w) := by
    apply test_inner
    intro z
    rw [ContinuousLinearMap.adjoint_inner_right,D_symm_gen]
  have eq : (ContinuousLinearMap.adjoint (D n)) x = D n x := by
    apply test_inner
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_left,he]
  rw [← ContinuousLinearMap.adjoint_inner_left,eq]

theorem D_bound (n : ℕ) (x : Sector) : ‖D n x‖ ≤ ‖x‖ := by
  have h := read_bound n (gen rest) x
  rw [gen_rest,Physical.unit,one_mul] at h
  rw [D,gen_rest]
  exact h

theorem B_bound (n : ℕ) (x : Sector) : ‖B n x‖ ≤ ‖x‖ :=
  (D_bound n _).trans (D_bound n x)

theorem B_inner (n : ℕ) (x y : Sector) :
    ⟪x,B n y⟫_ℂ = ⟪D n x,D n y⟫_ℂ := D_symm n x (D n y)

theorem B_symm (n : ℕ) (x y : Sector) :
    ⟪x,B n y⟫_ℂ = ⟪B n x,y⟫_ℂ := by
  rw [B_inner,D_symm]
  rfl

def twice (n : ℕ) (w : Modes) := damp (keep n) (damp (keep n) w)

def atten (n : ℕ) (w : Modes) :=
  ⟪gen rest,env n w⟫_ℂ * ⟪gen rest,env n (damp (keep n) w)⟫_ℂ

theorem B_gen (n : ℕ) (w : Modes) : B n (gen w) = atten n w • gen (twice n w) := by
  rw [B,ContinuousLinearMap.comp_apply,D_gen,map_smul,sys,D_gen,smul_smul]
  rfl

#print axioms read_bound
#print axioms D_symm
#print axioms B_bound
#print axioms B_inner
#print axioms B_gen
end ADM.Gowdy.Operator.Spectrum.Regular
