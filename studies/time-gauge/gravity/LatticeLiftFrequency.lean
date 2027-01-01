import LatticeLiftSpace

/-! # Right inverse of trace and divergence, one frequency at a time -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000
open LatticeTT (removed moment radial)

theorem invert_frequency {p : Lattice} (hp : p ≠ 0) (τ : ℝ) (b : Vec ℝ) :
    ∃ u : Vec ℝ, ∃ a : ℝ, diag (removed p u a) = τ ∧ radial p (removed p u a) = b := by
  let r := moment p b / freqSq p
  let a := (τ-r)/2
  let u := fun i => (b i - (r+a)/2 * (p i:ℝ))/freqSq p
  have h : freqSq p ≠ 0 := (LatticeTT.freqSq_pos hp).ne'
  have he (c : ℝ) : moment p (fun i => (b i-c*(p i:ℝ))/freqSq p) = r - c := by
    simp only [moment,mul_div_assoc',← Finset.sum_div,mul_sub,Finset.sum_sub_distrib]
    rw [show ∑ i, (p i:ℝ) * (c * (p i:ℝ)) = c * freqSq p by
      rw [freqSq,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring,
      sub_div,mul_div_cancel_right₀ _ h]
    rfl
  have hu : moment p u = r - (r+a)/2 := he _
  refine ⟨u,a,?_,?_⟩
  · rw [LatticeTT.removed_trace,hu]
    dsimp only [a]
    ring
  · funext j
    rw [LatticeTT.removed_radial,hu]
    dsimp only [u]
    rw [mul_div_cancel₀ _ h]
    ring

theorem tensor_trace (p : Lattice) (A : Tensor ℝ) (r : ℝ) :
    pair delta (tensor p A r) = diag A • sine p r := by
  simp only [pair_delta,tensor,diag,Finset.sum_smul]

theorem tensor_div (p : Lattice) (A : Tensor ℝ) (r : ℝ) (j : I) :
    divT chart (tensor p A r) j = radial p A j • cosine p r := by
  simp only [divT,tensor,Derivation.map_smul,LatticeTT.d_sine,smul_smul,radial,Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

def Solves (τ : R) (b : Vec R) : Prop :=
  ∃ P, Correction P ∧ pair delta P = τ ∧ divT chart P = b

theorem Solves.wave {p : Lattice} (hp : p ≠ 0) (τ : ℝ) (b : Vec ℝ) (r : ℝ) :
    Solves (τ • sine p r) (fun j => b j • cosine p r) := by
  obtain ⟨u,a,ht,hd⟩ := invert_frequency hp τ b
  refine ⟨_,Correction.removed p u a r,?_,?_⟩
  · rw [tensor_trace,ht]
  · funext j
    rw [tensor_div,hd]

theorem Solves.zero : Solves 0 0 :=
  ⟨0,Correction.zero,pair_zero _,by funext i; simp [divT]⟩

theorem Solves.one : Solves 1 0 := by
  refine ⟨_,Correction.removed 0 0 (1/3) (Real.pi/2),?_,?_⟩
  · rw [tensor_trace,LatticeTT.removed_trace]
    apply eval_ext
    intro x
    simp [sine_eval,phase,moment,Real.sin_pi_div_two]
  funext j
  rw [tensor_div]
  simp [radial]

variable {f g : R} {b d : Vec R}

theorem Solves.add (hf : Solves f b) (hg : Solves g d) : Solves (f+g) (b+d) := by
  obtain ⟨P,hP,rfl,rfl⟩ := hf
  obtain ⟨Q,hQ,rfl,rfl⟩ := hg
  exact ⟨_,hP.add hQ,pair_add _ _ _,div_add _ _⟩

theorem Solves.scale (hf : Solves f b) (c : ℝ) : Solves (c • f) (c • b) := by
  obtain ⟨P,hP,rfl,rfl⟩ := hf
  exact ⟨_,hP.scale c,pair_rate _ _ _,div_scale _ _⟩

#print axioms invert_frequency
#print axioms Solves.wave
#print axioms Solves.one
end ADM.Quantum.LatticeLift
