import GowdyVolumeSitesBase
import GowdyVolumeRotorRange
import GowdyVolumeTrialLocal

/-! # A uniform norm for the seven generators

The positive spatial spacing cancels before taking bounds on either
momentum. The resulting estimates are independent of the number of sites.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSites
open VolumeGraph VolumeRotor VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ} {Q : ZMod N → SiteOp N m}
local notation "A" => lattice N m δ η hbar
local notation "F" => X N m δ η hbar Q

def size (m : ℕ) (δ η hbar : ℝ) :=
  1 + extent m δ + extent m η + Real.exp (extent m δ) +
    2*|hbar/(2*δ)| + 2*|hbar/(2*η)|

private theorem size_bounds (m : ℕ) (δ η hbar : ℝ) :
    let K := size m δ η hbar
    1 ≤ K ∧ extent m δ ≤ K ∧ extent m η ≤ K ∧ Real.exp (extent m δ) ≤ K ∧
      2*|hbar/(2*δ)| ≤ K ∧ 2*|hbar/(2*η)| ≤ K := by
  dsimp only [size]
  have h₁ := extent_nonneg m δ
  have h₂ := extent_nonneg m η
  have h₃ := Real.exp_pos (extent m δ)
  have h₄ := abs_nonneg (hbar/(2*δ))
  have h₅ := abs_nonneg (hbar/(2*η))
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem one_le_size (m : ℕ) (δ η hbar : ℝ) : 1 ≤ size m δ η hbar :=
  (size_bounds m δ η hbar).1

private theorem diagonal_op {ι : Type} [Fintype ι] (f : ι → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ z, |f z| ≤ K) : ‖diagonal f‖ ≤ K :=
  ContinuousLinearMap.opNorm_le_bound _ hK fun _ =>
    VolumeTrial.diagonal_bound hK (fun z _ => h z)

theorem scaled_momentum_le (a b : ℝ) (i : ZMod N) (u : ZMod m × ZMod m) :
    ‖spacing N • momentum a b i u‖ ≤ 2*|b/(2*a)| := by
  have hs := spacing_pos N
  have hf : spacing N * factor N a b = b/(2*a) := by
    rw [factor,← div_div,mul_div_cancel₀ _ hs.ne']
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let U := pull (shiftAt i u)
  have hU : ‖U x - U.symm x‖ ≤ 2 * ‖x‖ :=
    (norm_sub_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map,two_mul])
  change ‖spacing N • ((-Complex.I * (factor N a b : ℂ)) • (U x - U.symm x))‖ ≤ _
  rw [norm_smul,norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,← mul_assoc,← abs_mul,hf]
  exact (mul_le_mul_of_nonneg_left hU (abs_nonneg _)).trans_eq (by ring)

theorem Valid.size_bound (h : Valid N m δ η hbar Q) (i : ZMod N × Fin 7) :
    ‖F i‖ ≤ size m δ η hbar := by
  obtain ⟨h₀,hq,hψ,he,hp,hM⟩ := size_bounds m δ η hbar
  rcases i with ⟨i,r⟩
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (h.norm i).trans h₀
  · exact (diagonal_op (readQ δ i) (extent_nonneg m δ) (readQ_bound δ i)).trans hq
  · exact (scaled_momentum_le δ hbar i ((1,0) : ZMod m × ZMod m)).trans hp
  · exact (diagonal_op (readPsi η i) (extent_nonneg m η) (readPsi_bound η i)).trans hψ
  · exact (scaled_momentum_le η hbar i ((0,1) : ZMod m × ZMod m)).trans hM
  · refine le_trans (diagonal_op (fun c : Config N m => Real.exp (readQ δ i c))
      (Real.exp_pos _).le ?_) he
    intro c
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (readQ_bound δ i c))
  · refine le_trans (diagonal_op (fun c : Config N m => Real.exp (-readQ δ i c))
      (Real.exp_pos _).le ?_) he
    intro c
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (readQ_bound δ i c))


#print axioms size
#print axioms one_le_size
#print axioms scaled_momentum_le
#print axioms Valid.size_bound
end ADM.Gowdy.VolumeSites
