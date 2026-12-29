import GowdyGeometryGlobal

/-!
# Riemann components detecting curvature in a vacuum wave

The definition of the curvature is fixed independently of its contraction.
The two displayed components will test whether periodic inhomogeneity
can be a coordinate description of a flat spacetime.
-/

noncomputable section
namespace ADM.Gowdy
open Finset
set_option maxHeartbeats 850000

/-- Rⁱⱼₖₗ, with the first index contravariant. -/
def riemann (G : Connection4) (i j k l : Four) : Field := fun p =>
  partialD k (G i j l) p - partialD l (G i j k) p +
  ∑ m, (G m j l p * G i k m p - G m j k p * G i l m p)

def Riem (φ γ : Field) := riemann (connection φ γ)

theorem metric_symm (φ γ : Field) (i j : Four) :
    metric φ γ i j = metric φ γ j i := by
  by_cases he : i = j
  · subst j; rfl
  · simp [metric, diagonal, he, Ne.symm he]

theorem torsion_free (φ γ : Field) (p : ℝ × ℝ) (i j k : Four) :
    connection φ γ i j k p = connection φ γ i k j p := by
  rw [connection_diag, connection_diag, metric_symm φ γ k i, metric_symm φ γ j i,
    metric_symm φ γ k j]
  ring

theorem ricci_trace (φ γ : Field) (p : ℝ × ℝ) (i j : Four) :
    Ric φ γ i j p = ∑ k, Riem φ γ k i k j p := by
  unfold Ric ricci Riem riemann
  simp only [sum_add_distrib, sum_sub_distrib]
  have h : (∑ k, ∑ l, connection φ γ k i j p * connection φ γ l k l p) =
      ∑ k, ∑ l, connection φ γ l i j p * connection φ γ k k l p := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [torsion_free φ γ p k l k]
  rw [h]

variable {φ γ : Field} (hφ : Regular φ) (hγ : Regular γ)
    (p : ℝ × ℝ) (hp : 0 < p.1)
include hφ hγ hp

theorem orbit_curvature :
    Riem φ γ 2 3 2 3 p =
      ratioZ φ γ p * (2 * dt φ p / p.1 - dt φ p ^ 2 + dx φ p ^ 2) / 4 := by
  simp [Riem, riemann, partialD, Fin.sum_univ_four, connection_eq hφ hγ p hp,
    slots, Bt, Bx, Ct, Cx]
  ring

theorem longitudinal_curvature :
    Riem φ γ 3 1 3 1 p =
      -(dx (dx φ) p)/2 + At φ γ p * Ct φ p + Ax φ γ p * Cx φ p - Cx φ p ^ 2 := by
  have e : dx (connection φ γ 3 1 3) p = dx (Cx φ) p :=
    dx_congr (fun q hq => connection_eq hφ hγ q hq 3 1 3) p hp
  simp [Riem, riemann, partialD, Fin.sum_univ_four, connection_eq hφ hγ p hp,
    slots, e, dx_Cx hφ p hp]
  ring

#print axioms metric_symm
#print axioms torsion_free
#print axioms ricci_trace
#print axioms orbit_curvature
#print axioms longitudinal_curvature

end ADM.Gowdy
