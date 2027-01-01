import GowdyVolumeBranchCross

/-! # A coherent input with two distinct limiting histories

The finite preparation is a sum of vectors in one Hilbert space.
The limiting overlap of two histories is the weighted sum of the two
intersection laws, so the relative phase drops out of every history. -/
noncomputable section
namespace ADM.Gowdy.VolumeBranch
open Filter History VolumeProp VolumeSequence ArealWindow
open Set MeasureTheory
open VolumeRotor (unitVector unitVector_norm)
open scoped InnerProductSpace ENNReal Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

section Fixed
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def prepare (s : ℝ) (v w : F) (α β : ℂ) (g f : Weyl.H) : Kin F :=
  α • encode s v g + β • encode s w f

theorem run_linear (T : Model F) (l : List Test) (α β : ℂ) (x y : Kin F) :
    run T l (α • x + β • y) = α • run T l x + β • run T l y := by
  induction l generalizing x y with
  | nil => rfl
  | cons i l hi =>
    simp only [run,project,map_add,map_smul,hi]

theorem run_smul (T : Model F) (l : List Test) (c : ℂ) (x : Kin F) :
    run T l (c • x) = c • run T l x := by
  simpa only [zero_smul,add_zero] using run_linear T l c 0 x x

omit [CompleteSpace F] in
private theorem expand_inner (α β : ℂ) (x y u z : F) :
    ⟪α • x + β • y,α • u + β • z⟫_ℂ =
      (((‖α‖^2 : ℝ):ℂ) * ⟪x,u⟫_ℂ + (conj α * β) * ⟪x,z⟫_ℂ) +
      ((conj β * α) * ⟪y,u⟫_ℂ + ((‖β‖^2 : ℝ):ℂ) * ⟪y,z⟫_ℂ) := by
  have hw (c : ℂ) : ((‖c‖^2 : ℝ):ℂ) = conj c * c := by
    rw [mul_comm (conj c),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,hw]
  ring

end Fixed

variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
variable {A : ∀ n, Model (E n)} {v w : ∀ n, E n} {s : ℕ → ℝ} {d e : ℝ → ℝ}

theorem overlap (hd : Matches A v s d) (he : Matches A w s e)
    (hv : ∀ n, ‖v n‖ = 1) (hw : ∀ n, ‖w n‖ = 1)
    (ho : Tendsto (fun n => ⟪v n,w n⟫_ℂ) atTop (𝓝 0))
    (α β : ℂ) (g f : Weyl.H) (l r : List Test) :
    Tendsto (fun n => ⟪run (A n) l (prepare (s n) (v n) (w n) α β g f),
      run (A n) r (prepare (s n) (v n) (w n) α β g f)⟫_ℂ) atTop
        (𝓝 (((‖α‖^2 * (law g (accept d l ∩ accept d r)).toReal +
          ‖β‖^2 * (law f (accept e l ∩ accept e r)).toReal : ℝ) : ℂ))) := by
  have ho' : Tendsto (fun n => ⟪w n,v n⟫_ℂ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (tendsto_zero_iff_norm_tendsto_zero.mp ho).congr
      (fun n => norm_inner_symm (𝕜 := ℂ) (v n) (w n))
  have h₁ := (hd.overlap hv l r g).const_mul ((‖α‖^2:ℝ):ℂ)
  have h₂ := (cross hd he hv hw ho l r g f).const_mul (conj α * β)
  have h₃ := (cross he hd hw hv ho' l r f g).const_mul (conj β * α)
  have h₄ := (he.overlap hw l r f).const_mul ((‖β‖^2:ℝ):ℂ)
  simpa only [prepare,run_linear,expand_inner,mul_zero,zero_add,add_zero,
    Complex.ofReal_add,Complex.ofReal_mul] using (h₁.add h₂).add (h₃.add h₄)

theorem probability (hd : Matches A v s d) (he : Matches A w s e)
    (hv : ∀ n, ‖v n‖ = 1) (hw : ∀ n, ‖w n‖ = 1)
    (ho : Tendsto (fun n => ⟪v n,w n⟫_ℂ) atTop (𝓝 0))
    (α β : ℂ) (g f : Weyl.H) (l : List Test) :
    Tendsto (fun n => ‖run (A n) l (prepare (s n) (v n) (w n) α β g f)‖^2) atTop
      (𝓝 (‖α‖^2 * (law g (accept d l)).toReal + ‖β‖^2 * (law f (accept e l)).toReal)) := by
  have ht := (Complex.continuous_re.tendsto _).comp
    (overlap hd he hv hw ho α β g f l l)
  have hre (n) (x : Kin (E n)) : (⟪x,x⟫_ℂ).re = ‖x‖^2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) x
  simpa only [Function.comp_def,inter_self,Complex.ofReal_re,hre] using ht

#print axioms prepare
#print axioms run_linear
#print axioms run_smul
#print axioms overlap
#print axioms probability
end ADM.Gowdy.VolumeBranch
