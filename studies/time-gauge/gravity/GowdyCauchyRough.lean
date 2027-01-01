import GowdyCauchyBessel
import GowdyCauchyGeometry
import GowdyUVStability

/-!
# A precise regularity obstruction under the exact Gaussian position laws

The full-measure event works simultaneously for every candidate field,
every independent rotation of each pair of modes and every error of
finite total square sum. No relation to a value at zero area is used.
-/
noncomputable section
namespace ADM.Gowdy.Cauchy
open Real MeasureTheory Filter ADM.Quantum.HJ UV
open scoped Topology
set_option maxHeartbeats 750000

variable {s t : ℝ}

theorem no_single_L2 (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ x ∂qLaw s t, ∀ (θ : Tower) (f : ℝ → ℝ), SpatialL2 f →
      ¬ Summable (fun n => (x n - fourier θ f n) ^ 2) := by
  filter_upwards [rough_q hs ht] with x hx
  intro θ f hf he
  apply hx
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ ((he.add (bessel hf θ)).mul_left 2)
  intro n
  dsimp
  nlinarith [sq_nonneg (x n - 2 * fourier θ f n)]

def finitePower (z : Paired) := Summable (fun n => z.1 n ^ 2 + z.2 n ^ 2)

theorem finitePower.add {u v : Paired} (hu : finitePower u) (hv : finitePower v) :
    finitePower (u+v) := by
  unfold finitePower at *
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ ((hu.add hv).mul_left 2)
  intro n
  simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
  nlinarith [sq_nonneg (u.1 n - v.1 n),sq_nonneg (u.2 n - v.2 n)]

theorem finitePower.neg {u : Paired} (hu : finitePower u) : finitePower (-u) := by
  simpa only [finitePower,Prod.fst_neg,Prod.snd_neg,Pi.neg_apply,neg_sq] using hu

theorem finitePower.radial {u : Paired} (hu : finitePower u) :
    Summable (fun n => radii u n ^ 2) := by
  simp only [radii, show ∀ n : ℕ, (√(u.1 n ^ 2 + u.2 n ^ 2))^2 = u.1 n ^ 2 + u.2 n ^ 2 from fun _ => Real.sq_sqrt (by positivity)]
  exact hu

theorem rotated_rough (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ z ∂bothQ s t, ∀ θ : Tower, ¬ finitePower (turn θ z) := by
  filter_upwards [radial_limit hs ht] with z hz
  intro θ h
  have he := h.radial
  rw [radii_invariant] at he
  exact (by positivity : 0 < 1/t).ne' (tendsto_nhds_unique hz (Sample.square_limit he))

theorem no_L2 (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ z ∂bothQ s t, ∀ (θ : Tower) (e : Paired), finitePower e →
      ¬ ∃ f : ℝ → ℝ, SpatialL2 f ∧ coordinates f = turn θ z + e := by
  filter_upwards [rotated_rough hs ht] with z hz
  rintro θ e he ⟨f,hf,h⟩
  have h₀ : finitePower (coordinates f) := coordinates_summable hf
  rw [h] at h₀
  exact hz θ (by simpa only [add_neg_cancel_right] using h₀.add he.neg)

theorem no_classical_slice (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ z ∂bothQ s t, ∀ (θ : Tower) (e : Paired), finitePower e →
      ∀ (φ : Field), Smooth2 φ → ∀ r : ℝ, 0 < r →
        coordinates (fun x => φ (r,x)) ≠ turn θ z + e := by
  filter_upwards [no_L2 hs ht] with z hz
  intro θ e he φ hf r hr h
  exact hz θ e he ⟨_,continuous_L2 ((snapshot hf hr).g2.continuous),h⟩

theorem no_classical_development (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ z ∂bothQ s t, ∀ (θ : Tower) (e : Paired), finitePower e →
      ¬ ∃ (d : Data) (c : ℝ) (φ γ : Field), Development d t c φ γ ∧
        coordinates (fun x => φ (t,x)) = turn θ z + e := by
  filter_upwards [no_classical_slice hs ht] with z hz
  rintro θ e he ⟨_,_,φ,_,h,hf⟩
  exact hz θ e he φ h.field t ht hf

#print axioms no_single_L2
#print axioms finitePower.add
#print axioms finitePower.neg
#print axioms finitePower.radial
#print axioms rotated_rough
#print axioms no_L2
#print axioms no_classical_slice
#print axioms no_classical_development
end ADM.Gowdy.Cauchy
