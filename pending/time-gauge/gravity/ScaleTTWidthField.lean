import ScaleTTWidthTrace
import ScaleTTUVDirection
import ScaleTTPairFrames

/-! # Independent width errors on the six sites

A normalized polarization has each component bounded by √2. Parseval
bounds the sum of the two absolute expansion coefficients by √2, so one
ray contributes at most twice the largest error in its two multipliers. -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace LatticeChart
open LatticeCharge (Site)
open LatticeReduced (kineticCubic curvatureCubic dual)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 970000
open LatticeTT (freq pol TT tensor)
open EinsteinVertex (A₁ A₂ A₃ norm₁ norm₂ norm₃ tt₁ tt₂ tt₃ wave₁ wave₂ wave₃)

variable {S : Finset Site} {n : ℕ} {d : ℝ}

private theorem tensor_bound {A : Tensor ℝ} (h : ∀ i j, |A i j| ≤ d)
    (p : LatticeTT.Lattice) (t : ℝ) : WidthBound (tensor p A t) d := by
  intro x i j
  rw [tensor,map_smul,smul_eq_mul,LocalHessian.sine_eval,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (h i j)

theorem WidthBound.wave (n : ℕ) (a b c : ℝ) :
    WidthBound (waveSum n a b c) (|a| + |b| + |c|) := by
  have h₁ : WidthBound (wave₁ n) 1 := tensor_bound (A := A₁)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [A₁]) _ _
  have h₂ : WidthBound (wave₂ n) 1 := tensor_bound (A := A₂)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [A₂]) _ _
  have h₃ : WidthBound (wave₃ n) 1 := tensor_bound (A := A₃)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [A₃]) _ _
  simpa only [waveSum,mul_one] using ((h₁.scale a).add (h₂.scale b)).add (h₃.scale c)

private theorem unit_bound (i : ↥S) : WidthBound (field (unitCoord i 1)) (Real.sqrt 2) := by
  rw [LatticeShear.unit_wave]
  apply tensor_bound
  intro j k
  let A := pol i.val.1.val i.val.2
  apply (Real.le_sqrt (abs_nonneg _) (by norm_num)).mpr
  rw [sq_abs,← LatticeTT.pol_norm (TensorForm.forward_ne i.val.1.property) i.val.2,pair]
  refine le_trans ?_ (Finset.single_le_sum (f := fun u => ∑ v, A u v * A u v)
    (fun u _ => Finset.sum_nonneg fun v _ => mul_self_nonneg _) (Finset.mem_univ j))
  rw [sq]
  exact Finset.single_le_sum (f := fun v => A j v * A j v)
    (fun v _ => mul_self_nonneg _) (Finset.mem_univ k)

/-- Signed error of the multiplier in the dual momentum. -/
def Frame.widthDrift (b : Frame) (r : ℝ) (i : Site) : ℝ :=
  Real.exp (-(2*r)) * b.width i ^ 2 - freq i.1.val / 2

theorem instant_match (r unit : ℝ) (hu : 0 < unit) (i : Site) :
    (Frame.instant r unit hu).width i ^ 2 = Real.exp (2*r) * freq i.1.val / 2 := by
  rw [Frame.instant_width,two_mul r,Real.exp_add,sq]

variable (b : Frame) (r : ℝ)

private def errorField (x : Coord S) : Tensor R :=
  dual r (field (waveMomentum b x)) -
  dual r (field (waveMomentum (Frame.instant r b.unit b.positive) x))

private theorem error_add (x y : Coord S) :
    errorField b r (x + y) = errorField b r x + errorField b r y := by
  simp only [errorField,dual,map_add,field_add,smul_add]
  abel

private theorem error_unit (i : ↥S) (a : ℝ) :
    errorField b r (a • unitCoord i 1) = a • (b.widthDrift r i.val • field (unitCoord i 1)) := by
  simp only [errorField,dual,map_smul,waveMomentum_unit,field_scale,smul_smul,
    instant_match,Frame.widthDrift]
  have he : a * (Real.exp (-(2*r)) * b.width i.val ^ 2 - freq i.val.1.val / 2) =
      Real.exp (-(2*r)) * (a * b.width i.val ^ 2) -
      Real.exp (-(2*r)) * (a * (Real.exp (2*r) * freq i.val.1.val / 2)) := by
    rw [Real.exp_neg]
    field_simp
  rw [he]
  exact (sub_smul _ _ (field (unitCoord i 1))).symm

private theorem error_ray (p : TensorForm.Ray) (hp : ∀ j : Fin 2, (p,j) ∈ S)
    {A : Tensor ℝ} (ht : TT p.val A) (hA : pair A A = 2)
    (hb : ∀ j : Fin 2, |b.widthDrift r (p,j)| ≤ d) :
    WidthBound (errorField b r (rayCosine p hp A)) (2*d) := by
  have hd := (abs_nonneg _).trans (hb 0)
  have hu (j : Fin 2) (a : ℝ) :
      WidthBound (errorField b r (a • unitCoord ⟨(p,j),hp j⟩ 1)) (|a| * (d * Real.sqrt 2)) := by
    rw [error_unit]
    exact (((unit_bound _).scale _).mono
      (mul_le_mul_of_nonneg_right (hb j) (Real.sqrt_nonneg _))).scale a
  rw [rayCosine,error_add]
  apply ((hu 0 _).add (hu 1 _)).mono
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right (pol_abs_sum (TensorForm.forward_ne p.property) ht hA)
    (by positivity : 0 ≤ d * Real.sqrt 2)).trans_eq ?_
  rw [mul_left_comm,← sq,Real.sq_sqrt (by norm_num),mul_comm]

variable (hn : 0 < n) (hS : waveSites n hn ⊆ S)

/-- A uniform componentwise estimate on the difference from the exactly
calibrated 3–4–5 momentum. Extra sites play no role. -/
theorem width_momentum_error (hb : ∀ i ∈ waveSites n hn, |b.widthDrift r i| ≤ d) :
    let x := waveCoord hn hS 1 1 1
    WidthBound (dual r (field (waveMomentum b x)) -
      waveSum n (3 * (n:ℝ) / 2) (4 * (n:ℝ) / 2) (5 * (n:ℝ) / 2)) (6*d) := by
  have hv := wave_dual hn hS (Frame.instant r b.unit b.positive) r
    (fun i _ => instant_match _ _ _ i) 1 1 1
  simp only [one_mul] at hv
  dsimp only
  rw [← hv]
  change WidthBound (errorField b r (waveCoord hn hS 1 1 1)) (6*d)
  have h₁ := error_ray b r (waveRay₁ n hn) (wave_mem₁ hn hS) (tt₁ n) norm₁
    (fun _ => hb _ ((mem_waveSites hn _).mpr (.inl rfl)))
  have h₂ := error_ray b r (waveRay₂ n hn) (wave_mem₂ hn hS) (tt₂ n) norm₂
    (fun _ => hb _ ((mem_waveSites hn _).mpr (.inr (.inl rfl))))
  have h₃ := error_ray b r (waveRay₃ n hn) (wave_mem₃ hn hS) (tt₃ n).reverse norm₃
    (fun _ => hb _ ((mem_waveSites hn _).mpr (.inr (.inr rfl))))
  simp only [waveCoord,one_smul,error_add]
  exact ((h₁.add h₂).add h₃).mono (le_of_eq (by ring))

#print axioms WidthBound.wave
#print axioms width_momentum_error

end ADM.Quantum.ScaleTT
