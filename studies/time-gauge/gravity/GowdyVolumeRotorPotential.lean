import GowdyVolumeRotorLattice
import GowdyVolumeGraph

/-! # The spatial interaction on the constant wave

Both momentum terms vanish on the constant wave. The remaining
operator has the exact nonlinear edge potential as its amplitude.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open Real VolumeGraph
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 3200

section Finite
variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem diagonal_sub (f g : ι → ℝ) :
    diagonal f - diagonal g = diagonal (fun c => f c - g c) := by
  ext x c
  rw [ContinuousLinearMap.sub_apply,PiLp.sub_apply,diagonal_apply,diagonal_apply,
    diagonal_apply,Complex.ofReal_sub,sub_mul]

omit [Fintype κ] in
theorem diagonal_mul (f g : ι → ℝ) :
    diagonal f * diagonal g = diagonal (fun c => f c * g c) := by
  ext x c
  rw [ContinuousLinearMap.mul_apply,diagonal_apply,diagonal_apply,diagonal_apply,
    Complex.ofReal_mul,mul_assoc]

omit [Fintype κ] in
theorem diagonal_smul (r : ℝ) (f : ι → ℝ) :
    r • diagonal f = diagonal (fun c => r * f c) := by
  ext x c
  rw [ContinuousLinearMap.smul_apply,← Complex.coe_smul,PiLp.smul_apply,smul_eq_mul,
    diagonal_apply,diagonal_apply,Complex.ofReal_mul,mul_assoc]

omit [Fintype κ] in
theorem square_diagonal (f : ι → ℝ) : square (diagonal f) = diagonal (fun c => f c ^ 2) := by
  rw [square,(diagonal_sa f).star_eq,diagonal_mul]
  simp only [sq]

theorem sum_apply (F : κ → Wave ι) (c : ι) :
    (∑ i, F i) c = ∑ i, F i c := by
  exact map_sum (EuclideanSpace.proj (𝕜 := ℂ) c) F Finset.univ

end Finite

variable {N m : ℕ}

def edgeQ (δ : ℝ) (i : ZMod N) (c : Config N m) :=
  (spacing N)⁻¹ * (readQ δ (i+1) c - readQ δ i c)

def edgePsi (η : ℝ) (i : ZMod N) (c : Config N m) :=
  (spacing N)⁻¹ * (readPsi η (i+1) c - readPsi η i c)

def wall (δ η b : ℝ) (i : ZMod N) (c : Config N m) :=
  (exp (readQ δ i c) * edgePsi η i c)^2 + (exp b)^2 * (edgeQ δ i c)^2

def potential [NeZero N] (δ η b : ℝ) (c : Config N m) :=
  (2*π*spacing N) * ∑ i, wall δ η b i c

theorem wall_nonneg (δ η b : ℝ) (i : ZMod N) (c : Config N m) :
    0 ≤ wall δ η b i c := by unfold wall; positivity

variable [NeZero N] [NeZero m] (δ η hbar : ℝ)
local notation "A" => lattice N m δ η hbar
local notation "v" => uniform (Config N m)

theorem diff_q (i : ZMod N) : diff (A).q i = diagonal (edgeQ δ i) := by
  change (spacing N)⁻¹ • (diagonal (readQ δ (i+1)) - diagonal (readQ δ i)) = _
  rw [diagonal_sub,diagonal_smul]
  rfl

theorem diff_ψ (i : ZMod N) : diff (A).ψ i = diagonal (edgePsi η i) := by
  change (spacing N)⁻¹ • (diagonal (readPsi η (i+1)) - diagonal (readPsi η i)) = _
  rw [diagonal_sub,diagonal_smul]
  rfl

theorem weighted_edge (i : ZMod N) :
    (A).up i * diff (A).ψ i =
      diagonal (fun c => exp (readQ δ i c) * edgePsi η i c) := by
  rw [diff_ψ]
  exact diagonal_mul _ _

theorem cell_uniform (b : ℝ) (i : ZMod N) (c : Config N m) :
    cell A b i v c = (wall δ η b i c : ℂ) := by
  have hz : square ((A).p i) v = 0 := by
    rw [square,ContinuousLinearMap.mul_apply,p_uniform,map_zero]
  have hm : square ((A).down i * (A).M i) v = 0 := by
    rw [square,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,M_uniform,
      map_zero,map_zero]
  rw [cell,staticPart,movingPart,weighted_edge,diff_q,square_diagonal,square_diagonal,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,hz,zero_add,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,hm,add_zero,
    ← Complex.coe_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    diagonal_apply,diagonal_apply,uniform_apply,mul_one,mul_one,wall,Complex.ofReal_add,
    Complex.ofReal_mul]

theorem C_uniform (b : ℝ) (c : Config N m) :
    C A b v c = (potential δ η b c : ℂ) := by
  rw [C,ContinuousLinearMap.smul_apply,← Complex.coe_smul,PiLp.smul_apply,smul_eq_mul,
    ContinuousLinearMap.sum_apply,sum_apply,potential]
  conv_rhs => rw [Complex.ofReal_mul,Complex.ofReal_sum]
  simp_rw [cell_uniform]

theorem P_uniform : P A v = 0 := by
  rw [P,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply]
  simp only [p_uniform,Finset.sum_const_zero,smul_zero]

theorem P_apply (x : Space N m) (c : Config N m) :
    P A x c = -Complex.I * ((hbar/(2*δ):ℝ) : ℂ) *
      ∑ i, (x (c + kick i (1,0)) - x (c - kick i (1,0))) := by
  have hs := spacing_pos N
  have hc : (spacing N) * factor N δ hbar = hbar/(2*δ) := by
    rw [factor,← div_div,mul_div_cancel₀ _ hs.ne']
  rw [P,ContinuousLinearMap.smul_apply,← Complex.coe_smul,PiLp.smul_apply,smul_eq_mul,
    ContinuousLinearMap.sum_apply,sum_apply,← hc,Complex.ofReal_mul]
  simp_rw [p_apply]
  rw [← Finset.mul_sum]
  ring

theorem physical_P_flat (b : ℝ) :
    (physical A).P b (flat N m δ η hbar) = 0 := by
  apply Subtype.ext
  rw [physical_P]
  exact P_uniform δ η hbar

theorem physical_C_flat (b : ℝ) (c : Config N m) :
    ((physical A).C b (flat N m δ η hbar) : Space N m) c = (potential δ η b c : ℂ) := by
  rw [physical_C]
  exact C_uniform δ η hbar b c

#print axioms diagonal_sub
#print axioms diagonal_mul
#print axioms diagonal_smul
#print axioms square_diagonal
#print axioms sum_apply
#print axioms edgeQ
#print axioms edgePsi
#print axioms wall
#print axioms potential
#print axioms wall_nonneg
#print axioms diff_q
#print axioms diff_ψ
#print axioms weighted_edge
#print axioms cell_uniform
#print axioms C_uniform
#print axioms P_uniform
#print axioms P_apply
#print axioms physical_P_flat
#print axioms physical_C_flat
end ADM.Gowdy.VolumeRotor
