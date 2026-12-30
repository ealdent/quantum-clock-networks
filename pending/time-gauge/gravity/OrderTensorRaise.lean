import OrderTensorMetric
import OrderTensorSpectrum

/-! # Metric homogeneity fixes the next visible coefficient -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace TensorSeries

open Family
variable {B : Theory} {n k l : ℤ} {p q : Wave}

def Advances (A : Op) (k : ℤ) := ∀ ⦃n : ℤ⦄ ⦃p : Wave⦄, Weight n p → Weight (n+k) (A p)

theorem Advances.bracket {A C : Op} (a : Advances A n) (b : Advances C k) :
    Advances (br A C) (n+k) := by
  intro j p h
  rw [br_apply]
  have e := a (b h)
  have u := b (a h)
  rw [show j+k+n = j+(n+k) by omega] at e
  rw [add_assoc] at u
  exact weight_sub e u

theorem Advances.scale {A : Op} (h : Advances A n) (r : ℂ) : Advances (r • A) n :=
  fun _ _ e => (h e).scale _

theorem a_K (N : R) : Advances (gravK N) 6 := fun _ _ e => geo_K N e

theorem a_C (c : ℝ) : Advances (M (HJ.correction c 0)) (-2) :=
  fun _ _ e => geo_first c e

theorem a_cross (c : ℝ) (N : R) : Advances (crossOp c N) 4 := by
  exact ((a_K N).bracket (a_C c)).scale Complex.I

theorem a_pair (c : ℝ) (N : R) : Advances (pairOp c N) 2 := by
  have a := (((a_K N).bracket (a_C c)).bracket (a_C c)).scale (-1/2)
  rw [double,smul_smul,show (-1/2:ℂ)*(-2) = 1 by norm_num,
    show ∀ A : Op, (1:ℂ) • A = A by intro; module] at a
  exact a

theorem visible_leading (h : Weight n p) (c : ℝ) :
    Later (n+2) (compareOp c 1 p - lin c 1 p) := by
  have a := Later.term (le_refl _) (a_pair c 1 h)
  have b := Later.term (by omega : n+2 ≤ n+4) (a_cross c 1 h)
  have d := Later.term (by omega : n+2 ≤ n+6) (a_K 1 h)
  rw [compareOp,LinearMap.add_apply,LinearMap.add_apply,LinearMap.add_apply,
    show ∀ x y z w : Wave, x+y+z+w-x=y+z+w by intros; abel]
  exact (a.add b).add d

theorem visible_kernel (h : Weight n p) (hn : 0 < n) (e : Later (n+1) (compareOp B.c 1 p)) :
    p ∈ away := by
  have w := e.sub ((visible_leading h B.c).lower (by omega))
  rw [sub_sub_cancel,lin,geo_linear B.c h] at w
  let r := Complex.I * (rateH B.c:ℂ) * (n:ℂ) / 3
  have hr : r ≠ 0 := by
    have hu := B.speed
    unfold r
    exact div_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hu))
      (by exact_mod_cast hn.ne')) (by norm_num)
  have t := separated (h.scale r) w (by omega)
  simpa only [inv_smul_smul₀ hr] using away.smul_mem r⁻¹ t

theorem Visible.kernel (h : Visible n p) (hn : 0 < n) (e : Later (n+1) (compareOp B.c 1 p)) :
    p ∈ away := by
  obtain ⟨v,a,u⟩ := h
  have k := e.sub (.discard (away_compare B 1 u))
  rw [map_sub,sub_sub_cancel] at k
  simpa only [sub_add_cancel] using away.add_mem u (visible_kernel a hn k)

#print axioms a_pair
#print axioms visible_leading
#print axioms Visible.kernel

end TensorSeries
end Order

end ADM.Quantum.Response
