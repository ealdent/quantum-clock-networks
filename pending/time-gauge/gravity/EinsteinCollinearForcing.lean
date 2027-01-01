import EinsteinCollinearQuadrature

/-! # What the polynomial coefficient implies for the vacuum

A Wick pair supported within one ray gives a zero first-chaos term.
The distinct-ray contribution uses the position readings already
constructed on the transported physical vacuum. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset LatticeTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

namespace Collinear

open HJ.Flow.DeSitter.Torus
open TensorForm (Ray forward_ne Forward)
open HJ.TensorCubic (planeMode V signs forcing forcing_eq V_phase)
open scoped InnerProductSpace

def realMode (i : TensorForm.Index) :=
  planeMode (i.1,i.2.1) (TensorForm.shift i.2.2)

theorem coincident (i j k : TensorForm.Index) (h : i.1 = j.1) :
    vertex (realMode i) (realMode j) (realMode k) = 0 := by
  have hp := forward_ne i.1.property
  have hq := forward_ne j.1.property
  have hr := forward_ne k.1.property
  exact vertex_repeat hp hq hr (pol_tt hp _) (pol_tt hq _) (pol_tt hr _)
    _ _ _ (.inl (congrArg Subtype.val h))

/-- A covariance can mix polarizations and both real quadratures on one
ray. Only its absence between different rays is used. -/
theorem first_contraction (s : Finset TensorForm.Index)
    (W : TensorForm.Index → TensorForm.Index → ℂ)
    (hw : ∀ i j, i.1 ≠ j.1 → W i j = 0) (k : TensorForm.Index) :
    ∑ i ∈ s, ∑ j ∈ s, W i j *
      (vertex (realMode i) (realMode j) (realMode k) : ℂ) = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases h : i.1 = j.1
  · rw [coincident i j k h,Complex.ofReal_zero,mul_zero]
  · rw [hw i j h,zero_mul]

variable (e : Catalog) (c t : ℝ)

def transition (W : Ordered e → ℂ) (g : Ordered e) :=
  W g * (V g.val : ℂ) * g.val.amplitude₃ c t

def response (W : Ordered e → ℂ) (s : Finset Site) : Space :=
  ∑ g ∈ cutoff e s, W g • forcing g.val e c t

theorem response_eq (W : Ordered e → ℂ) (s : Finset Site) :
    response e c t W s =
      (∑ g ∈ cutoff e s, Burst.term e c t (transition e c t W) g : fixed e).val := by
  rw [response,Submodule.coe_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [forcing_eq,Triad.source_eq,Burst.term,transition,Submodule.coe_smul,Submodule.coe_smul,
    smul_smul,smul_smul,mul_assoc]

theorem response_mem (W : Ordered e → ℂ) (s : Finset Site) :
    response e c t W s ∈ fixed e := by
  rw [response_eq]
  exact Subtype.property _

variable {X : Type} {L : Filter X} [L.NeBot] {s : X → Finset Site}

theorem sum_limit_iff (hs : Tendsto s L atTop) (B : Ordered e → ℂ) (z : fixed e) :
    Tendsto (fun n => ∑ g ∈ cutoff e (s n), Burst.term e c t B g) L (𝓝 z) ↔
      Summable (fun g => ‖B g‖^2) ∧ z = Burst.synth e c t B := by
  classical
  have lim (h : Summable (fun g => ‖B g‖^2)) :
      Tendsto (fun n => ∑ g ∈ cutoff e (s n), Burst.term e c t B g)
        L (𝓝 (Burst.synth e c t B)) :=
    (Burst.hasSum e c t B h).comp ((cutoff_tendsto e).comp hs)
  constructor
  · intro hz
    have hz' : ∀ g : Ordered e, ⟪g.val.excited e c t,z⟫_ℂ = B g := by
      intro g
      have he : Tendsto (fun n => ⟪g.val.excited e c t,
          ∑ a ∈ cutoff e (s n), Burst.term e c t B a⟫_ℂ) L
          (𝓝 ⟪g.val.excited e c t,z⟫_ℂ) := tendsto_const_nhds.inner hz
      apply tendsto_nhds_unique he
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hs.eventually (eventually_ge_atTop g.val.support)] with n hn
      have hg : g ∈ cutoff e (s n) := mem_cutoff.mpr hn
      rw [inner_sum,sum_eq_single_of_mem g hg,Burst.inner_positive,if_pos rfl]
      intro a _ ha
      rw [Burst.inner_positive,if_neg ha.symm]
    have h := (Burst.necessary e c t B hz').1
    exact ⟨h,tendsto_nhds_unique hz (lim h)⟩
  · rintro ⟨h,rfl⟩
    exact lim h

/-- For every exhaustive family of finite site sets the criterion is
necessary and sufficient, even for convergence in the ambient space. -/
theorem response_limit_iff (hs : Tendsto s L atTop) (W : Ordered e → ℂ) (z : Space) :
    Tendsto (fun n => response e c t W (s n)) L (𝓝 z) ↔
      Summable (fun g => ‖transition e c t W g‖^2) ∧
        z = (Burst.synth e c t (transition e c t W)).val := by
  constructor
  · intro hz
    have hm : z ∈ fixed e := (closed e).mem_of_tendsto hz
      (Eventually.of_forall fun _ => response_mem e c t W _)
    have h : Tendsto (fun n => ∑ g ∈ cutoff e (s n), Burst.term e c t (transition e c t W) g)
        L (𝓝 (⟨z,hm⟩ : fixed e)) := by
      rw [tendsto_subtype_rng]
      simpa only [response_eq] using hz
    obtain ⟨hsum,hz'⟩ := (sum_limit_iff e c t hs (transition e c t W) _).mp h
    exact ⟨hsum,congrArg Subtype.val hz'⟩
  · rintro ⟨h,rfl⟩
    simp only [response_eq]
    exact tendsto_subtype_rng.mp ((sum_limit_iff e c t hs (transition e c t W) _).mpr ⟨h,rfl⟩)

#print axioms first_contraction
#print axioms response_eq
#print axioms sum_limit_iff
#print axioms response_limit_iff
end Collinear
end ADM.Quantum.EinsteinVertex
