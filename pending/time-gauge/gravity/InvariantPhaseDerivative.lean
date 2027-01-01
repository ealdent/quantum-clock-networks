import InvariantPhaseLocal

/-! # Differentiating the scalar phases

The product rule applies both before and after evaluating at a metric
and scalar configuration. In particular it covers the actual variation
along any configuration-space direction.
-/
noncomputable section
namespace ADM.Quantum.InvariantPhase
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 850000

section Leibniz
variable {B : Type} [CommRing B] [Algebra ℝ B] {ρ : L →ₐ[ℝ] B} {d : L → B}

private structure Along (ρ : L →ₐ[ℝ] B) (d : L → B) : Prop where
  add : ∀ x y, d (x+y) = d x + d y
  mul : ∀ x y, d (x*y) = d x * ρ y + ρ x * d y

namespace Along

private theorem zero (h : Along ρ d) : d 0 = 0 := by
  have he := h.add 0 0
  rw [zero_add] at he
  exact (add_left_cancel (he.symm.trans (add_zero (d 0)).symm))

private theorem one (h : Along ρ d) : d 1 = 0 := by
  have he := h.mul 1 1
  rw [one_mul,map_one,mul_one,one_mul] at he
  exact (add_left_cancel (he.symm.trans (add_zero (d 1)).symm))

private theorem sub (h : Along ρ d) (x y : L) : d (x-y) = d x - d y := by
  rw [eq_sub_iff_add_eq,← h.add,show x-y+y = x by ring]

private theorem read_sub (ρ : L →ₐ[ℝ] B) (x y : L) : ρ (x-y) = ρ x - ρ y := by
  rw [eq_sub_iff_add_eq,← map_add,show x-y+y = x by ring]

private theorem df (h : Along ρ d) : d f = 2*ρ scalar*d scalar := by
  rw [f,pow_two,h.add,h.one,h.mul]
  ring

private theorem dc (h : Along ρ d) : ρ f*d c = -(ρ s)*d scalar := by
  have he := congrArg d c_sq
  rw [pow_two,h.mul,h.mul,h.df,map_mul,h.one] at he
  have hx := congrArg ρ c_sq
  rw [map_mul,map_pow,map_one] at hx
  rw [s,map_mul]
  linear_combination
    (half B * ρ f * ρ c)*he - (2*half B)*(ρ f*d c + ρ scalar * ρ c * d scalar)*hx
      - (ρ f*d c + ρ scalar * ρ c * d scalar)*(two_half (R := B))

private theorem ds (h : Along ρ d) : ρ f*d s = ρ c*d scalar := by
  rw [s,h.mul]
  have he := h.dc
  rw [s,map_mul] at he
  have hf : ρ f = 1 + (ρ scalar)^2 := by rw [f,map_add,map_one,map_pow]
  linear_combination ρ scalar * he + ρ c * d scalar * hf

private theorem power_derivative (h : Along ρ d) (n : ℕ) :
    ρ f*d (cn n) = -(n:B)*ρ (sn n)*d scalar ∧
    ρ f*d (sn n) = (n:B)*ρ (cn n)*d scalar := by
  induction n with
  | zero => simp [cn_zero,sn_zero,h.one,h.zero]
  | succ n ih =>
    rw [cn_succ,sn_succ,h.sub,h.add,h.mul,h.mul,h.mul,h.mul]
    simp only [read_sub,map_add,map_mul,Nat.cast_succ]
    constructor
    · linear_combination ρ c*ih.1 + ρ (cn n)*h.dc - ρ s*ih.2 - ρ (sn n)*h.ds
    · linear_combination ρ c*ih.2 + ρ (sn n)*h.dc + ρ s*ih.1 + ρ (cn n)*h.ds

private theorem chain (h : Along ρ d) (n : ℕ) :
    d (Cn n) = ρ (dCn n) * d scalar ∧ d (Sn n) = ρ (dSn n) * d scalar := by
  obtain ⟨hc,hs⟩ := h.power_derivative n
  simp only [Cn,Sn,dCn,dSn,h.mul,h.df,hc,hs,read_sub,map_add,map_mul,map_ofNat,map_natCast]
  constructor <;> ring

end Along
end Leibniz

theorem derivative (D : Derivation ℝ L L) (n : ℕ) :
    D (Cn n) = dCn n * D scalar ∧ D (Sn n) = dSn n * D scalar := by
  have h : Along (AlgHom.id ℝ L) D := by
    refine ⟨fun a b => map_add D a b,fun a b => ?_⟩
    simp only [Derivation.leibniz,AlgHom.id_apply,smul_eq_mul]
    ring
  exact h.chain n

def Slope (a da : L) : Prop :=
  ∀ z : Q, ∀ w : Fields J,
    region.velocity z a w = region.read z da * region.velocity z scalar w

private theorem velocity (n : ℕ) (z : Q) (w : Fields J) :
    region.velocity z (Cn n) w = region.read z (dCn n) * region.velocity z scalar w ∧
    region.velocity z (Sn n) w = region.read z (dSn n) * region.velocity z scalar w := by
  have h : Along (region.read z) (fun a => region.velocity z a w) :=
    ⟨fun a b => region.velocity_add z a b w,fun a b => region.velocity_mul z a b w⟩
  exact h.chain n

theorem slope_Cn (n : ℕ) : Slope (Cn n) (dCn n) := fun z w => (velocity n z w).1
theorem slope_Sn (n : ℕ) : Slope (Sn n) (dSn n) := fun z w => (velocity n z w).2

theorem velocity_Cn (n : ℕ) (z : Q) (w : Fields J) :
    region.velocity z (Cn n) w = region.read z (dCn n) * region.velocity z scalar w :=
  slope_Cn n z w

theorem velocity_Sn (n : ℕ) (z : Q) (w : Fields J) :
    region.velocity z (Sn n) w = region.read z (dSn n) * region.velocity z scalar w :=
  slope_Sn n z w

theorem gradient_Cn (n : ℕ) (z : Q) (i : I) :
    chart.d i (region.read z (Cn n)) = region.read z (dCn n) * chart.d i (phi z) := by
  rw [← Region.read_space,(derivative (region.space.d i) n).1,map_mul,Region.read_space,read_scalar]

theorem gradient_Sn (n : ℕ) (z : Q) (i : I) :
    chart.d i (region.read z (Sn n)) = region.read z (dSn n) * chart.d i (phi z) := by
  rw [← Region.read_space,(derivative (region.space.d i) n).2,map_mul,Region.read_space,read_scalar]

#print axioms derivative
#print axioms slope_Cn
#print axioms slope_Sn
#print axioms velocity_Cn
#print axioms velocity_Sn
#print axioms gradient_Cn
#print axioms gradient_Sn
end ADM.Quantum.InvariantPhase
