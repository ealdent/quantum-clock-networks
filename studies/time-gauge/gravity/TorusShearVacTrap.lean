import TorusShearVacAxis

/-! # First-order incompatibility at the complex shear determinant zero -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {l : Label ι} {o : Phase ι} {f h : Phase ι → ℂ} {t : ℂ}

variable {v u d e : ℂ}

def trC (x y a : ℂ) := 3*a + 2*(x*y)
def kinC (x y a : ℂ) := (2*x^2 - 3/2)*a^2 + 2*((x*y)*a) + 2*y^2

theorem trC_real (x y a : ℝ) : trC x y a = (G x y a : ℂ) := by
  rw [trC,G]; push_cast; ring

theorem kinC_real (x y a : ℝ) : kinC x y a = (K x y a : ℂ) := by
  rw [kinC,K]; push_cast; ring

/-- At x=1, K=0 forces t=-2y and hence G=-4y. The Euler derivative of
the squared equation would force G=0 whenever the coupling is nonzero. -/
theorem pole {κ y a m n : ℂ} (hc : κ ≠ 0) (hy : y ≠ 0)
    (hv : kinC 1 y a ^ 2 = κ^2 * ((1-1^2) * trC 1 y a ^ 2))
    (hd : 2 * kinC 1 y a * m =
      κ^2 * ((0-2*1*1) * trC 1 y a ^ 2 + (1-1^2) * (2 * trC 1 y a * n))) : False := by
  have hk : kinC 1 y a = 0 := by simpa using hv
  have ht : a+2*y = 0 := by
    have he : (a+2*y)^2 = 0 := by unfold kinC at hk; linear_combination 2*hk
    exact sq_eq_zero_iff.mp he
  have hg : trC 1 y a = -4*y := by unfold trC; linear_combination 3*ht
  rw [hk,hg] at hd
  norm_num at hd
  exact hd.elim hc hy

theorem obstruction {k : Phase ι → ℂ} {κ y a m : ℂ} (hc : κ ≠ 0) (hy : y ≠ 0)
    (hx : Reads l o t f 1 1) (hg : Reads l o t h y y) (hk : Reads l o t k a m)
    (he : (fun z => kinC (f z) (h z) (k z) ^ 2) =ᶠ[𝓝 o]
      fun z => κ^2 * ((1 - (f z)^2) * trC (f z) (h z) (k z) ^ 2)) : False := by
  have hG := (hk.scale 3).add ((hx.mul hg).scale 2)
  have hK := ((((hx.sq.scale 2).sub (reads_const l o t (3/2))).mul hk.sq).add
    (((hx.mul hg).mul hk).scale 2)).add (hg.sq.scale 2)
  have hR := (((reads_const l o t 1).sub hx.sq).mul hG.sq).scale (κ^2)
  have eq := hK.sq.eq hR he
  exact pole hc hy eq.1 eq.2

#print axioms pole
#print axioms obstruction

end ADM.Quantum.TorusShearVac
