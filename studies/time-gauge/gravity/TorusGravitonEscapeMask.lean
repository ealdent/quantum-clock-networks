import TorusGravitonLocal

/-! # Orthogonal occupation projections inside the physical neutral Hilbert space -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Escape
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc End neutral vacuum Space)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 700000
variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {μ : AllOcc}
  {s c a h t δ ε b : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

theorem mass_sum (x : ↥neutral) :
    HasSum (fun μ => ‖x.val μ‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Submodule.norm_coe]
    using lp.hasSum_norm (p:=2) (by norm_num) x.val

def masked (A : Set AllOcc) (x : ↥neutral) : ↥neutral := by
  let f : AllOcc → ℂ := fun μ => if μ ∈ A then x.val μ else 0
  have hf : Summable (fun μ => ‖f μ‖^2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun μ => ?_) (mass_sum x).summable
    dsimp [f]
    split
    · exact le_rfl
    · simp
  have hv : Memℓp f 2 := memℓp_gen (by simpa using hf)
  refine ⟨⟨f,hv⟩,fun μ hμ => ?_⟩
  change (if μ ∈ A then x.val μ else 0) = 0
  rw [x.property μ hμ,ite_self]

theorem masked_apply (A : Set AllOcc) (x : ↥neutral) (μ : AllOcc) :
    (masked A x).val μ = if μ ∈ A then x.val μ else 0 := rfl

theorem masked_le (A : Set AllOcc) (x : ↥neutral) : ‖masked A x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq (hasSum_le (fun μ => ?_) (mass_sum _) (mass_sum x)) (norm_nonneg _)
  rw [masked_apply]
  split
  · exact le_rfl
  · simp

def project (A : Set AllOcc) : End :=
  (LinearMap.mkContinuous
    ({ toFun := masked A
       map_add' := by
         intro x y
         apply Subtype.ext
         apply lp.ext
         funext μ
         change (masked A (x+y)).val μ = (masked A x).val μ + (masked A y).val μ
         rw [masked_apply,masked_apply,masked_apply]
         split <;> simp
       map_smul' := by
         intro z x
         apply Subtype.ext
         apply lp.ext
         funext μ
         change (masked A (z • x)).val μ = z • (masked A x).val μ
         rw [masked_apply,masked_apply]
         split <;> simp } : ↥neutral →ₗ[ℂ] ↥neutral) 1
    (fun x => (masked_le A x).trans_eq (one_mul _).symm))

theorem project_apply (A : Set AllOcc) (x : ↥neutral) (μ : AllOcc) :
    (project A x).val μ = if μ ∈ A then x.val μ else 0 := rfl

theorem project_le (A : Set AllOcc) (x : ↥neutral) : ‖project A x‖ ≤ ‖x‖ := masked_le A x

theorem project_idem (A : Set AllOcc) (x : ↥neutral) : project A (project A x) = project A x := by
  refine Subtype.ext (lp.ext (funext fun μ => ?_))
  by_cases h : μ ∈ A <;> simp [project_apply,h]

theorem project_inner (A : Set AllOcc) (x y : ↥neutral) :
    ⟪project A x,y⟫_ℂ = ⟪x,project A y⟫_ℂ := by
  change ⟪(project A x).val,y.val⟫_ℂ = ⟪x.val,(project A y).val⟫_ℂ
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact tsum_congr fun μ => by rw [project_apply,project_apply]; split <;> simp

theorem project_mono {A B : Set AllOcc} (h : A ⊆ B) (x : ↥neutral) :
    ‖project A x‖ ≤ ‖project B x‖ := by
  have he : project A (project B x) = project A x := by
    refine Subtype.ext (lp.ext (funext fun μ => ?_))
    by_cases hμ : μ ∈ A
    · simp only [project_apply,if_pos hμ,if_pos (h hμ)]
    simp only [project_apply,if_neg hμ]
  rw [← he]
  exact project_le _ _

#print axioms mass_sum
#print axioms project_apply
#print axioms project_le
#print axioms project_idem
#print axioms project_inner
#print axioms project_mono

end ADM.Quantum.Osgood.Pair.Escape
