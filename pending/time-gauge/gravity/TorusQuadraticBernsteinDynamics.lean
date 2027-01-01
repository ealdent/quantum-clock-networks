import TorusQuadraticBernsteinBase

/-! # Polynomial locality and exact transport of the Bernstein weights -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Bernstein
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Pair
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c a C ε : ℝ} {u : Atlas s c} {A : Finset Site} {T P : End} {n : ℕ} {y : ℝ}

private theorem pow_supported (h : Supported A T) (m : ℕ) : Supported A (T^m) := by
  induction m with
  | zero => rw [pow_zero]; exact unit_supported _
  | succ m ih => rw [pow_succ]; exact ih.mul h

private theorem nsmul_supported (h : Supported A T) (m : ℕ) : Supported A (m • T) := by
  induction m with
  | zero => rw [zero_nsmul]; exact zero_supported _
  | succ m ih => rw [succ_nsmul]; exact ih.add h

theorem W_supported (h : Supported A T) (n : ℕ) (k : Fin (n+1)) :
    Supported A (W T n k) := by
  have hy : Supported A (Sample.yes T) := ((unit_supported _).add h).scale _
  have hn : Supported A (Sample.no T) := by
    have hl := h.scale (-1)
    erw [neg_one_smul ℂ T] at hl
    rw [Sample.no,sub_eq_add_neg]
    exact ((unit_supported _).add hl).scale _
  exact nsmul_supported ((pow_supported hy _).mul (pow_supported hn _)) _

private theorem sum_supported {ι : Type} (P : ι → End) (hp : ∀ i, Supported A (P i))
    (S : Finset ι) : Supported A (∑ i ∈ S, P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_supported _
  | @insert i S hi ih => rw [Finset.sum_insert hi]; exact (hp i).add ih

theorem blend_supported {P : Fin (n+1) → End} (h : Supported A T)
    (hp : ∀ k, Supported A (P k)) : Supported A (blend T n P) :=
  sum_supported (fun k => W T n k * P k) (fun k => (W_supported h n k).mul (hp k)) _

def instW (T : instruments) (n : ℕ) (k : Fin (n+1)) : instruments :=
  n.choose k.val • (((((1/2:ℝ):ℂ) • (1+T))^k.val) *
    ((((1/2:ℝ):ℂ) • (1-T))^(n-k.val)))

def instBlend (T : instruments) (n : ℕ) (P : Fin (n+1) → instruments) : instruments :=
  ∑ k, instW T n k * P k

@[simp] theorem instW_val (T : instruments) (n : ℕ) (k : Fin (n+1)) :
    (instW T n k).val = W T.val n k := by
  have scale (r : ℂ) (Q : instruments) : instruments.subtype (r • Q) = r • instruments.subtype Q := rfl
  change instruments.subtype (instW T n k) = _
  simp only [instW,map_nsmul,map_mul,map_pow,scale,map_add,map_one,map_sub]
  rfl

@[simp] theorem instBlend_val (T : instruments) (n : ℕ) (P : Fin (n+1) → instruments) :
    (instBlend T n P).val = blend T.val n (fun k => (P k).val) := by
  change instruments.subtype (instBlend T n P) = _
  rw [instBlend,map_sum,blend]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  exact congrArg (· * (P k).val) (instW_val T n k)

variable (w : Window u a) (p q : Reading a)

theorem dynamics_W (T : instruments) (n : ℕ) (k : Fin (n+1)) :
    dynamics w p q (instW T n k) = instW (dynamics w p q T) n k := by
  have scale (r : ℂ) (Q : instruments) : dynamics w p q (r • Q) = r • dynamics w p q Q :=
    evolveOp_smul w p q r Q
  simp only [instW,map_nsmul,map_mul,map_pow,scale,map_add,map_one,map_sub]

theorem dynamics_blend (T : instruments) (n : ℕ) (P : Fin (n+1) → instruments) :
    dynamics w p q (instBlend T n P) =
      instBlend (dynamics w p q T) n (fun k => dynamics w p q (P k)) := by
  simp only [instBlend,map_sum,map_mul,dynamics_W]

#print axioms W_supported
#print axioms blend_supported
#print axioms instW_val
#print axioms instBlend_val
#print axioms dynamics_W
#print axioms dynamics_blend

end ADM.Quantum.Osgood.Quadratic.Bernstein
