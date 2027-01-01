import GowdyVolumeUVFrozenTower

/-! # Auxiliary frozen trajectories belong to the row graph at every auxiliary time -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Frozen
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}


def path (s b : ℝ) (v : Radiation) (t k : ℝ) :=
  phase (k*(s*t)) • fixedTower k b t v

theorem path_zero (s b : ℝ) (v : Radiation) (k : ℝ) : path s b v 0 k = v := by
  simp [path,fixed_zero,phase_zero]

theorem path_graph (s b t : ℝ) (hk : k ≠ 0) (hf : ∀ n, ∃ z, f.val n = ray z) :
    ∃ y : Radiation, HasDerivAt (fun u => path s b (Product.ket f) u k) y t ∧
      (path s b (Product.ket f) t k,Complex.I • y) ∈ rowGraph s k b := by
  obtain ⟨y,hy,hd⟩ := fixed_strong hk b t hf
  have hp : HasDerivAt (fun u => phase (k*(s*u)))
      (phase (k*(s*t)) * ((k:ℂ)*s*Complex.I)) t := by
    simpa only [mul_zero,sub_zero] using affine_deriv s 0 k t
  have hr (n : ℕ) : ∃ z, family k b t n (f.val n) = ray z := by
    obtain ⟨z,hz⟩ := hf n
    rw [hz]
    exact ⟨_,fixedSite_label _ _ _⟩
  have he := row_evolved s b hk hf (V := family k b t) (fixed_limit hk b t) hr hy
  refine ⟨_,hp.smul hd,?_⟩
  rw [add_comm (_ • y),mul_smul,← smul_add,smul_comm Complex.I (phase _)]
  exact (rowGraph s k b).smul_mem (phase (k*(s*t))) he

theorem path_diff (s b t : ℝ) (k : ℝ) (hf : ∀ n, ∃ z, f.val n = ray z) :
    DifferentiableAt ℝ (fun u => path s b (Product.ket f) u k) t := by
  by_cases hk : k ≠ 0
  · obtain ⟨y,hy,_⟩ := path_graph s b t hk hf
    exact hy.differentiableAt
  · have h : k = 0 := not_ne_iff.mp hk
    simp only [path,h,zero_mul,phase_zero,one_smul,fixedTower,ne_eq,not_true_eq_false,
      ↓reduceDIte]
    exact differentiableAt_const _

theorem path_measurable (s b : ℝ) (x : Radiation) (t : ℝ) :
    StronglyMeasurable (path s b x t) := by
  have hc : Continuous (fun k : ℝ => phase (k*(s*t))) :=
    phase_cont.comp (continuous_id.mul continuous_const)
  exact hc.stronglyMeasurable.smul (fixed_measurable b t x (Y := fun k => fixedTower k b t x)
    (fun k hk => fixed_limit hk b t x))

theorem path_uniform (s b : ℝ) (hf : ∀ n, ∃ z, f.val n = ray z) (L U : ℝ) :
    ∀ᵐ k : ℝ, ∃ C : ℝ, ∀ t ∈ Icc L U, ∀ u ∈ Icc L U,
      ‖path s b (Product.ket f) t k - path s b (Product.ket f) u k‖ ≤ C * |t-u| := by
  have hne : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with k hk
  obtain ⟨C,_,hC⟩ := fixed_uniform hk b L U hf
  refine ⟨C+|k| * |s| * ‖Product.ket f‖,fun t ht u hu => ?_⟩
  have hp := phase_wave_le k s 0 t u
    (fixedTower k b t (Product.ket f)) (fixedTower k b u (Product.ket f))
  rw [mul_zero,sub_zero,sub_zero,LinearIsometryEquiv.norm_map] at hp
  refine hp.trans ?_
  rw [add_mul,mul_right_comm (|k| * |s|) |t-u|]
  exact add_le_add (hC t ht u hu) le_rfl

#print axioms path_zero
#print axioms path_graph
#print axioms path_diff
#print axioms path_measurable
#print axioms path_uniform

end ADM.Gowdy.VolumeUV.Frozen
