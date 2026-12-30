import ChernHelicityBlock

/-! # Nonlinear response on a straight transverse block

The two axial profiles are independent. Neither the determinant nor the
inverse metric is assumed constant in space. The derivation keeps the
cubic connection trace, the trace part and the skew part of the
Christoffel symbols until their cancellations have been checked. -/
noncomputable section
namespace ADM.Quantum.Chern.Helicity
open TorusSpace Wheeler HJ ADM.Chern
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

variable {S : Type} [CommRing S]

private def inv (d x y : S) : Tensor S :=
  ![![1,0,0], ![0,d*(1-x),-d*y], ![0,-d*y,d*(1+x)]]

private theorem inverse_block (d x y : S) (h : d*(1-(x^2+y^2)) = 1) :
    act (inv d x y) (Family.block 1 x y) = delta := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [act,inv,Family.block,delta,Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h

private def full (s t d r u : S) : Connection S :=
  ![![![0,0,0], ![0,s,-t], ![0,-t,-s]],
    ![![0,-d*s+u,d*t-r], ![-d*s+u,0,0], ![d*t-r,0,0]],
    ![![0,d*t+r,d*s+u], ![d*t+r,0,0], ![d*s+u,0,0]]]

variable [Algebra ℝ S] {C : Chart S}

private theorem full_density (s t d r u : S) : density C (full s t d r u) =
    4 * d * (t * C.d 0 s - s * C.d 0 t) := by
  simp [density,cyc,tr,diag,full,slice,dT,act,Fin.sum_univ_three,
    Derivation.leibniz,smul_eq_mul]
  ring

private theorem full_levi {x y : S} (hx : Axial C x) (hy : Axial C y) (d : S) :
    levi C (Family.block 1 x y) (inv d x y) =
      full (-(half S)*C.d 0 x) (half S*C.d 0 y) d
        (d*(x*(half S*C.d 0 y)+y*(-(half S)*C.d 0 x)))
        (d*(x*(-(half S)*C.d 0 x)-y*(half S*C.d 0 y))) := by
  funext l i j
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [levi,firstKind,Family.block,inv,full,hx 1 (by decide),hx 2 (by decide),
      hy 1 (by decide),hy 2 (by decide),Fin.sum_univ_three] <;> ring

private theorem block_density {x y : S} (hx : Axial C x) (hy : Axial C y) (d : S) :
    density C (levi C (Family.block 1 x y) (inv d x y)) =
      d * (C.d 0 x * C.d 0 (C.d 0 y) - C.d 0 y * C.d 0 (C.d 0 x)) := by
  rw [full_levi hx hy,full_density]
  simp only [Derivation.leibniz,smul_eq_mul,d_half,map_neg,neg_zero,mul_zero,add_zero]
  calc
    _ = (2 * half S)^2 * (d *
        (C.d 0 x * C.d 0 (C.d 0 y) - C.d 0 y * C.d 0 (C.d 0 x))) := by ring
    _ = _ := by rw [two_half,one_pow,one_mul]

theorem read_block {x y : R} (z : Q) (hq : (g z).q = Family.block 1 x y)
    (hx : Axial chart x) (hy : Axial chart y) :
    region.read z label = (g z).w^2 *
      (chart.d 0 x * chart.d 0 (chart.d 0 y) - chart.d 0 y * chart.d 0 (chart.d 0 x)) := by
  have hd : (g z).w^2 * det (g z).q = 1 := by
    rw [← g_square,← sq,mul_comm,← mul_pow,(g z).volume,one_pow]
  rw [hq,Family.block_det,one_pow] at hd
  have hi : act (inv ((g z).w^2) x y) (g z).q = delta := by
    rw [hq]
    exact inverse_block _ _ _ hd
  have hb : (g z).b = inv ((g z).w^2) x y := by
    rw [← delta_act (g z).b, ← hi, act_assoc, (g z).reverse, act_delta]
  have hg : (g z).G = levi chart (g z).q (g z).b := rfl
  rw [read_label,hg,hq,hb,block_density hx hy]

#print axioms read_block
end ADM.Quantum.Chern.Helicity
