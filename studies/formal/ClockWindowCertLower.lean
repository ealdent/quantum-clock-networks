import Formal.ClockWindowCertCenter

/-!
The origin in the convex hull of a cosine curve is necessary for
the full rule. A positive trigonometric polynomial rules it out,
including at the endpoints of the proposed interval.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Real
variable {A G I : Type} [Fintype A]
variable {E : I → ℝ} {a L H r : ℝ} {ω : G → ℝ}

def feasible (ω : G → ℝ) (r : ℝ) :=
  0 ∈ convexHull ℝ (curve ω '' Set.Icc 0 r)

theorem necessary (R : Rule E a A) (h : FromPairs E ω)
    (w : ∀ i, R.time i ∈ Set.Icc L H) (d : |a| * (H-L) ≤ 2*r) : feasible ω r := by
  unfold feasible
  rw [← average R h ((L+H)/2)]
  apply (convex_convexHull ℝ _).sum_mem (fun i _ => (R.positive i).le) R.total
  intro i _
  exact subset_convexHull ℝ _ ⟨_,inside R w d i,rfl⟩

variable [Fintype G]

def polynomial (ω c : G → ℝ) (t : ℝ) := ∑ g, c g * cos (ω g * t)

theorem exclude (c : G → ℝ) (h : ∀ t ∈ Set.Icc 0 r, 0 < polynomial ω c t) :
    ¬feasible ω r := by
  intro f
  obtain ⟨J,k,z,p,m,_,u,e,y⟩ := eq_pos_convex_span_of_mem_convexHull f
  haveI : Nonempty J := by
    by_contra! g
    simp at e
  have b (j : J) : 0 < p j * ∑ g, c g * z j g := by
    obtain ⟨t,d,s⟩ := m (Set.mem_range_self j)
    rw [← s]
    exact mul_pos (u j) (h t d)
  have q := sum_pos (s:=univ) (fun j _ => b j) univ_nonempty
  simp only [mul_sum] at q
  rw [sum_comm] at q
  have l (g : G) : (∑ j, p j * (c g * z j g)) = 0 := by
    have i := congrFun y g
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at i
    simp_rw [mul_left_comm (p _) (c g),← mul_sum,i,mul_zero]
  simp [l] at q

theorem lower (c : G → ℝ) (h : ∀ t ∈ Set.Icc 0 r, 0 < polynomial ω c t)
    (R : Rule E a A) (p : FromPairs E ω) (w : ∀ i, R.time i ∈ Set.Icc L H) :
    2*r < |a| * (H-L) := by
  exact lt_of_not_ge fun d => exclude c h (necessary R p w d)

end ClockNetwork.WindowCert
