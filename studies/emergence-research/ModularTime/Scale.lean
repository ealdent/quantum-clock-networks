import ModularTime.RateRepair
import ModularTime.Pell

/-! Preserve the 1/ε recurrence scale under an exact constraint on
the mean. Times are measured in turns of the calibrated transition. -/
namespace ModularTime.Resolution
open Set Metric Filter Topology
open scoped BigOperators
noncomputable section
variable {I W : Type*} [Fintype I] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {U : ℝ → W →L[ℝ] W} {A : W →L[ℝ] W} {w : I → ℝ} {x : I → W}

open Real
def beat (U : ℝ → W →L[ℝ] W) (x : I → W) (B : ℝ) :=
  ∀ (i : I) (p q : ℤ), dist (U p (x i)) (x i) ≤ B * |√2*p-q|

theorem beat.near {B : ℝ} (h : beat U x B) (p : 0 < B)
    {δ : ℝ} (d : 0 < δ) (l : δ ≤ 1) (t : I → ℝ) :
    ∃ s : I → ℝ, ‖s-t‖ ≤ 5/δ ∧ dist (act U (s,x)) x ≤ B*δ := by
  choose a b r m using fun i => Pell.cover d l (t i)
  refine ⟨fun i => a i,(pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_,?_⟩
  · intro i
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using r i
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  exact (show ‖U (a i) (x i)-x i‖ ≤ _ by rw [← dist_eq_norm];exact h i (a i) (b i)).trans
    (mul_le_mul_of_nonneg_left (m i).le p.le)

theorem inverse_scale [CompleteSpace W] (h : Motion U A) (v : spanning A w x)
    {B : ℝ} (beats : beat U x B) (p : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ε ≤ r →
      ∀ t : I → ℝ, ∃ s : I → ℝ, ‖s-t‖ ≤ C/ε ∧
        dist (act U (s,x)) x ≤ ε ∧ mean w (act U (s,x)) = mean w x := by
  obtain ⟨k,g,b,l,L,f,adjust⟩ := stable h v
  let d := k/(L*B)
  have dpos : 0 < d := by unfold d;positivity
  refine ⟨1/L+5/d,by positivity,min 1 (min (b*L) (1/d)),by positivity,?_⟩
  intro ε e small t
  obtain ⟨one,s⟩ := le_min_iff.mp small
  obtain ⟨le,co⟩ := le_min_iff.mp s
  have z : d*ε ≤ 1 := (le_div_iff₀' dpos).mp co
  obtain ⟨u,near,c⟩ := beats.near p (by positivity : 0 < d*ε) z t
  rw [show B*(d*ε) = k*(ε/L) by unfold d;field_simp] at c
  obtain ⟨a,close,y,q⟩ := adjust (ε/L) (by positivity) ((div_le_iff₀ f).mpr le)
    _ c _ (by rw [dist_self];positivity : dist (mean w x) (mean w x) ≤ _)
  have same : act U (a,act U (u,x)) = act U (a+u,x) := by ext i;simp [act,h.step]
  rw [same,mul_div_cancel₀ _ f.ne'] at y
  rw [same] at q
  refine ⟨a+u,?_,y,q⟩
  rw [add_sub_assoc]
  refine (norm_add_le _ _).trans ((add_le_add close near).trans ?_)
  rw [add_div]
  have leq : ε/L ≤ 1/L/ε := by
    rw [le_div_iff₀ e,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) f.le
  exact le_of_eq_of_le (by ring : ε/L+5/(d*ε) = ε/L+5/d/ε) (add_le_add leq le_rfl)

end
end ModularTime.Resolution
