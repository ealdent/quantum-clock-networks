import DiffJetThree

/-! # Smooth Fourier probes and the exact mean of each mode -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

namespace Three
open TorusSpace

abbrev Frequency := Fin 3 → ℤ

def covector (k : Frequency) : Point →L[ℝ] ℝ :=
  ∑ i, (k i : ℝ) • ContinuousLinearMap.proj i

theorem covector_axis (k : Frequency) (i : Fin 3) :
    covector k (TorusSpace.axis i) = (k i : ℝ) := by
  simp [covector,ContinuousLinearMap.sum_apply,TorusSpace.axis]

def phase (k : Frequency) (θ : ℝ) (x : Point) := θ + covector k x

theorem phase_line (k : Frequency) (θ : ℝ) (x : Point) (i : Fin 3) (t : ℝ) :
    phase k θ (x + t • TorusSpace.axis i) = phase k θ x + (k i : ℝ)*t := by
  rw [phase,phase,map_add,map_smul,covector_axis,smul_eq_mul,← add_assoc,mul_comm t]

theorem phase_smooth (k : Frequency) (θ : ℝ) : ContDiff ℝ ∞ (phase k θ) :=
  contDiff_const.add (covector k).contDiff

def cosine (k : Frequency) (θ : ℝ) : R :=
  ⟨fun x => Real.cos (phase k θ x), (phase_smooth k θ).cos, by
    intro i x
    simp only [phase_line,Real.cos_add_int_mul_two_pi]⟩

def sine (k : Frequency) (θ : ℝ) : R :=
  ⟨fun x => Real.sin (phase k θ x), (phase_smooth k θ).sin, by
    intro i x
    simp only [phase_line,Real.sin_add_int_mul_two_pi]⟩

theorem d_sine (k : Frequency) (θ : ℝ) (i : Fin 3) :
    chart.d i (sine k θ) = (k i : ℝ) • cosine k θ := by
  apply eval_ext
  intro x
  have h := hasDerivAt_axis i (sine k θ) x 0
  simp only [zero_smul,add_zero] at h
  rw [map_smul]
  change HasDerivAt (fun t => Real.sin (phase k θ (x + t • TorusSpace.axis i))) _ _ at h
  simp_rw [phase_line] at h
  have a : HasDerivAt (fun t : ℝ => phase k θ x + (k i : ℝ)*t) (k i : ℝ) 0 := by
    simpa only [mul_one,id_eq,zero_add] using
      (hasDerivAt_const (0:ℝ) (phase k θ x)).fun_add
        ((hasDerivAt_id (0:ℝ)).const_mul (k i : ℝ))
  have e := h.unique a.sin
  change _ = (k i : ℝ)*Real.cos (phase k θ x)
  simpa only [mul_zero,add_zero,mul_comm] using e

theorem has_frequency {k : Frequency} (hk : k ≠ 0) : ∃ i, (k i : ℝ) ≠ 0 := by
  by_contra! h
  apply hk
  funext i
  exact_mod_cast h i

theorem avg_cosine {k : Frequency} (hk : k ≠ 0) (θ : ℝ) : avg (cosine k θ) = 0 := by
  obtain ⟨i,hi⟩ := has_frequency hk
  have e := stokes i (sine k θ)
  rw [d_sine,map_smul,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left hi

/-- Arbitrary phase and vector polarization. -/
def mode (k : Frequency) (θ : ℝ) (w : Point) : Field := fun i => w i • cosine k θ

theorem vector_mode (k : Frequency) (θ : ℝ) (w x : Point) :
    vector (mode k θ w) x = Real.cos (phase k θ x) • w := by
  funext i
  change eval x (w i • cosine k θ) = Real.cos (phase k θ x) * w i
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

theorem mean_mode {k : Frequency} (hk : k ≠ 0) (θ : ℝ) (w : Point) :
    mean (mode k θ w) = 0 := by
  funext i
  change avg (w i • cosine k θ) = 0
  rw [map_smul,avg_cosine hk,smul_zero]

theorem mean_zero_mode (θ : ℝ) (w x : Point) :
    mean (mode 0 θ w) = vector (mode 0 θ w) x := by
  have e : cosine 0 θ = Real.cos θ • (1:R) := by
    apply eval_ext
    intro y
    rw [map_smul,map_one]
    change Real.cos (phase 0 θ y) = _
    simp [phase,covector]
  funext i
  change avg (w i • cosine 0 θ) = eval x (w i • cosine 0 θ)
  rw [e,map_smul,map_smul,map_smul,map_smul,avg_one,map_one]

#print axioms d_sine
#print axioms avg_cosine
#print axioms mean_mode
#print axioms mean_zero_mode
end Three
end ADM.DiffJet
