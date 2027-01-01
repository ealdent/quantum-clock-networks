import WhiteCubicBound

/-! # No Hilbert vector with local cubic third coefficient

This is a statement about the existing Gaussian completion. It rules out
bounded approximants even for convergence tested on the single family
(a, sin k, sin k) of triples. -/
noncomputable section
namespace ADM.Quantum.HalfFock.WhiteCubic
open TorusSpace Filter Axis
open Oscillator (Layer)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000


/-- The coefficient is viewed without a factorial. The cubic polynomial
with amplitude β therefore calls for c = 6β. -/
def localForm (a : R) (c : ℂ) (f g h : R) : ℂ := c * (avg (a*f*g*h) : ℂ)

theorem localForm_target (a : R) (c : ℂ) (k : ℕ) :
    localForm a c a (HJ.mode k) (HJ.mode k) = c * (target a k : ℂ) := by
  rw [localForm,target,mul_assoc (a*a)]

/-- A net of vectors acquiring the prescribed coefficients has unbounded
norm, even when only the probes with two equal sine legs are tested. -/
theorem norm_blowup {ι : Type*} {l : Filter ι} {ψ : ι → Space}
    {a : R} (ha : a ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (he : ∀ k, Tendsto (fun i => coefficient (ψ i) a (HJ.mode k) (HJ.mode k))
      l (𝓝 (c * (target a k : ℂ)))) :
    Tendsto (fun i => ‖ψ i‖^2) l atTop := by
  obtain ⟨K,hK⟩ := blocks ha
  have hv := variance_pos ha
  have hc' := norm_pos_iff.mpr hc
  have hu : Tendsto (fun n : ℕ => (n:ℝ)*(‖c‖^2*variance a/16)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨n,hb,hn⟩ := ((hu.eventually (eventually_gt_atTop b)).and
    (eventually_gt_atTop 0)).exists
  have ht : Tendsto (fun i => ⟪block a K n,ψ i⟫_ℂ) l (𝓝 (c * (mass a K n : ℂ))) := by
    simp only [block_inner,mass,Complex.ofReal_sum,Finset.mul_sum]
    exact tendsto_finset_sum _ fun j _ => he (K+j)
  have hpos : 0 < (n:ℝ) * variance a := by positivity
  have hlim : b * ((n:ℝ)*variance a) < ‖c * (mass a K n : ℂ)‖^2 := by
    apply lt_of_lt_of_le _ (mass_lower ha (hK n).2 c)
    apply mul_lt_mul_of_pos_right _ hpos
    change b < (n:ℝ)*(‖c‖^2*variance a/16) at hb
    linarith
  filter_upwards [(ht.norm.pow 2).eventually (lt_mem_nhds hlim)] with i hi
  exact le_of_mul_le_mul_right (hi.le.trans (block_upper (hK n).1 (ψ i))) hpos

theorem no_vector_probes {a : R} (ha : a ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    ¬∃ ψ : Space, ∀ k, coefficient ψ a (HJ.mode k) (HJ.mode k) = c*(target a k:ℂ) := by
  rintro ⟨ψ,he⟩
  have h := norm_blowup (ψ:=fun _ : ℕ => ψ) (l:=atTop) ha hc
    (fun k => by simp only [he]; exact tendsto_const_nhds)
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds h

/-- No vector in the Gaussian completion represents any nonzero multiple
of the local cubic trilinear form, for any nonzero smooth real weight. -/
theorem no_vector {a : R} (ha : a ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    ¬∃ ψ : Space, ∀ f g h : R, coefficient ψ f g h = c * (avg (a*f*g*h) : ℂ) := by
  rintro ⟨ψ,he⟩
  exact no_vector_probes ha hc ⟨ψ,fun k =>
    (he a (HJ.mode k) (HJ.mode k)).trans (localForm_target a c k)⟩

#print axioms norm_blowup
#print axioms no_vector_probes
#print axioms no_vector
end ADM.Quantum.HalfFock.WhiteCubic
