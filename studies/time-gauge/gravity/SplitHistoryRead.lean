import SplitHistoryMass
import SplitThin

/-! # A complete finite reading reconstructs the gravity trajectory -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {U : ℝ → Slice.Pair.Op H}


/-- Partial contraction against the physical clock reading. Coordinates
c below are in the conjugate clock, consistent with `slice`. -/
def read {m : ℕ} (χ : ℓ²(Fin m,H)) (c : ℓ²(Fin m,ℂ)) := ∑ i, c i • χ i

theorem read_inner {m : ℕ} (χ : ℓ²(Fin m,H)) (c : ℓ²(Fin m,ℂ)) (y : H) :
    ⟪read χ c,y⟫_ℂ = ⟪c,slice χ y⟫_ℂ := by
  simp only [read,sum_inner,inner_smul_left,lp.inner_eq_tsum,tsum_fintype,
    RCLike.inner_apply,slice_apply,mul_comm]

namespace Device

variable (D : Device A) {F : TimeFrame D.E}

/-- Each weighted outcome of the fixed measurement gives the same
Schrödinger orbit, with the prescribed probability weight. -/
theorem conditional (hu : Dynamics A U) (W : ThinFrame F) (x : H) (a : Fin F.n) :
    read (D.encode x) (W.tick a) = (Real.sqrt (W.p a):ℂ) • U (F.time a) x := by
  rw [read,←D.diagonal hu,Finset.smul_sum]
  exact sum_congr rfl fun i _ => by rw [W.tick_apply,encode_apply,mul_smul]

theorem probability (hu : Dynamics A U) (W : ThinFrame F) {x : H} (hx : ‖x‖ = 1)
    (a : Fin F.n) : ‖read (D.encode x) (W.tick a)‖^2 = W.p a := by
  rw [D.conditional hu,norm_smul,Recovery.unitary_norm hu.law,hx,mul_one,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (W.nonneg _)]

theorem normalized (hu : Dynamics A U) (W : ThinFrame F) {x : H} (hx : ‖x‖ = 1)
    {a : Fin F.n} (ha : a ∈ W.active) :
    (‖read (D.encode x) (W.tick a)‖:ℂ)⁻¹ • read (D.encode x) (W.tick a) = U (F.time a) x := by
  have hp : (Real.sqrt (W.p a):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ((W.mem_active _).mp ha)).ne'
  rw [D.conditional hu,norm_smul,Recovery.unitary_norm hu.law,hx,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    inv_smul_smul₀ hp]

/-- All branches, including zero-weight labels. -/
theorem average (hu : Dynamics A U) (W : ThinFrame F) (x y : H) :
    ∑ a, W.p a * ‖⟪U (F.time a) x,y⟫_ℂ‖^2 = ‖slice (D.encode x) y‖^2 := by
  rw [←W.parseval]
  refine sum_congr rfl fun a _ => ?_
  rw [← read_inner,D.conditional hu,inner_smul_left,Complex.conj_ofReal,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (W.nonneg _)]

end Device

#print axioms read
#print axioms read_inner
#print axioms Device.conditional
#print axioms Device.probability
#print axioms Device.normalized
#print axioms Device.average

end ADM.Split.Clock
