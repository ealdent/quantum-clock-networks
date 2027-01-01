import GowdyVolumeAccelOrigin

/-! # Exact cancellation of the centered kinetic terms

The first momenta commute with every field translation. The second
momentum annihilates the origin packet and its momentum image. Thus
the commutator on this packet reduces to the spatial potential.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph VolumeRotor Filter Real
open scoped Topology InnerProductSpace Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar : ℝ)
local notation "A" => lattice N m δ η hbar
local notation "x₀" => origin N m

theorem momentum_swap (s t : ℝ) (i j : ZMod N) (u v : ZMod m × ZMod m) (x : Space N m) :
    momentum s hbar i u (momentum t hbar j v x) =
      momentum t hbar j v (momentum s hbar i u x) := by
  ext c
  have he (a b : Config N m) : c + a - b = c - b + a := by abel
  have ht (a b : Config N m) : c - a - b = c - b - a := by abel
  simp only [momentum_apply]
  rw [add_right_comm c (kick i u) (kick j v),he (kick i u),he (kick j v),ht (kick i u)]
  ring

theorem momentum_P (s : ℝ) (i : ZMod N) (u : ZMod m × ZMod m) (x : Space N m) :
    momentum s hbar i u (P A x) = P A (momentum s hbar i u x) := by
  rw [P,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ← Complex.coe_smul,← Complex.coe_smul,map_smul,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.sum_apply,map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => momentum_swap hbar s δ i j u (1,0) x)

theorem M_P_origin (i : ZMod N) : (A).M i (P A x₀) = 0 := by
  have h : (A).M i (P A x₀) = P A ((A).M i x₀) :=
    momentum_P δ η hbar η i (0,1) x₀
  rw [h,M_origin,map_zero]

def kinetic (L : Lattice N (Space N m)) := (2*π*spacing N) • ∑ i, square (L.p i)

theorem kinetic_P (x : Space N m) : kinetic A (P A x) = P A (kinetic A x) := by
  have h (j : ZMod N) (v : Space N m) : (A).p j (P A v) = P A ((A).p j v) :=
    momentum_P δ η hbar δ j (1,0) v
  rw [kinetic,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ← Complex.coe_smul,← Complex.coe_smul,map_smul,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.sum_apply,map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [square,((A).p_sa j).star_eq,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,h,h]

theorem growing_origin : growing A x₀ = 0 := by
  have h (i : ZMod N) : diff (A).q i x₀ = 0 := by
    ext c
    rw [diff_q,diagonal_apply,PiLp.zero_apply]
    by_cases hc : zeroQ c
    · simp [edgeQ,hc.read]
    rw [origin_zero hc,mul_zero]
  have he (i : ZMod N) : movingPart A i x₀ = 0 := by
    rw [movingPart,ContinuousLinearMap.add_apply,square,ContinuousLinearMap.mul_apply,h,
      map_zero,square,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      M_origin,map_zero,map_zero,add_zero]
  rw [growing,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply]
  simp only [he,Finset.sum_const_zero,smul_zero]

theorem cell_on (b : ℝ) (i : ZMod N) (x : Space N m) (hx : (A).M i x = 0) :
    cell A b i x = square ((A).p i) x + diagonal (wall δ η b i) x := by
  have hm : square ((A).down i * (A).M i) x = 0 := by
    rw [square,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hx,
      map_zero,map_zero]
  rw [cell,staticPart,movingPart,weighted_edge,diff_q,square_diagonal,square_diagonal,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply,hm,add_zero,add_assoc]
  ext c
  rw [PiLp.add_apply,PiLp.add_apply,PiLp.add_apply,← Complex.coe_smul,PiLp.smul_apply,
    smul_eq_mul,diagonal_apply,diagonal_apply,diagonal_apply,wall,Complex.ofReal_add,
    Complex.ofReal_mul,add_mul,mul_assoc]

theorem C_on (b : ℝ) (x : Space N m) (hx : ∀ i, (A).M i x = 0) :
    C A b x = kinetic A x + diagonal (potential δ η b) x := by
  rw [C,kinetic,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply]
  simp_rw [fun i => cell_on δ η hbar b i x (hx i)]
  rw [Finset.sum_add_distrib,smul_add]
  congr 1
  ext c
  rw [← Complex.coe_smul,PiLp.smul_apply,smul_eq_mul,sum_apply,diagonal_apply,
    potential]
  conv_rhs => rw [Complex.ofReal_mul,Complex.ofReal_sum,mul_assoc,Finset.sum_mul]
  simp only [diagonal_apply]

theorem acceleration_origin (b : ℝ) :
    (numerator (physical A) b (fixedOrigin N m δ η hbar) : Space N m) =
      bracket (P A) (diagonal (potential δ η b)) x₀ := by
  rw [physical_acceleration]
  change (2 * exp b ^ 2) • growing A x₀ + Complex.I •
    (P A (C A b x₀) - C A b (P A x₀)) = _
  rw [growing_origin,smul_zero,zero_add,C_on δ η hbar b _ (M_origin δ η hbar),
    C_on δ η hbar b _ (M_P_origin δ η hbar),map_add,kinetic_P,
    add_sub_add_left_eq_sub,bracket_apply]


#print axioms momentum_swap
#print axioms momentum_P
#print axioms M_P_origin
#print axioms kinetic
#print axioms kinetic_P
#print axioms growing_origin
#print axioms cell_on
#print axioms C_on
#print axioms acceleration_origin
end ADM.Gowdy.VolumeAccel
