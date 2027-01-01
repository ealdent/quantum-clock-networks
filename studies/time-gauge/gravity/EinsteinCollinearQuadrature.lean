import EinsteinCollinearPacket
import TensorCubicQuadrature

/-! # The exact finite spatial cubic in the canonical tensor coordinates -/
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

def wave (u : Site → Fin 2 → ℝ) (x : Site) : Tensor R :=
  ∑ i : Fin 2, u x i • planeMode x (TensorForm.shift i)

def packet (s : Finset Site) (u : Site → Fin 2 → ℝ) : Tensor R :=
  ∑ x ∈ s, wave u x

/-- Each sine and cosine amplitude is independent. -/
def triadValue (g : Triad) (u : Site → Fin 2 → ℝ) :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, u g.a i * u g.b j * u g.d l *
    HJ.TensorCubic.coefficient g i j l

theorem vertex_add₂ (A B C D : Tensor R) :
    vertex A (B+D) C = vertex A B C + vertex A D C := by
  rw [vertex_cycle,vertex_add,vertex_cycle A B,vertex_cycle A D]

theorem vertex_add₃ (A B C D : Tensor R) :
    vertex A B (C+D) = vertex A B C + vertex A B D := by
  rw [vertex_cycle,vertex_add₂,vertex_cycle A B,vertex_cycle A B]

theorem triad_eq (g : Triad) (u : Site → Fin 2 → ℝ) :
    vertex (wave u g.a) (wave u g.b) (wave u g.d) = triadValue g u := by
  simp only [wave,triadValue,HJ.TensorCubic.coefficient,Fin.sum_univ_two,
    vertex_add,vertex_add₂,vertex_add₃,vertex_smul]
  ring

theorem triad_signs (g : Triad) (u : Site → Fin 2 → ℝ) :
    triadValue g u = V g *
      (u g.a 1 * u g.b 1 * u g.d 1 - u g.a 0 * u g.b 0 * u g.d 1 +
        u g.a 0 * u g.b 1 * u g.d 0 + u g.a 1 * u g.b 0 * u g.d 0) := by
  simp [triadValue,Fin.sum_univ_two,signs]
  ring

theorem wave_covered (e : Catalog) (u : Site → Fin 2 → ℝ) (x y z : Site)
    (hv : ordered (wave u x) (wave u y) (wave u z) ≠ 0) :
    ∃ g : Ordered e, g.val.support = {x,y,z} := by
  by_contra hn
  apply hv
  rw [wave,wave,wave,ordered_sum₁]
  refine sum_eq_zero fun i _ => ?_
  rw [ordered_sum₂]
  refine sum_eq_zero fun j _ => ?_
  rw [ordered_sum₃]
  refine sum_eq_zero fun l _ => ?_
  rw [ordered_smul]
  apply mul_eq_zero_of_right
  by_contra h
  exact hn (ordered_covered e x y z (pol_tt (forward_ne x.1.property) _)
    (pol_tt (forward_ne y.1.property) _) (pol_tt (forward_ne z.1.property) _) h).exists

/-- No omitted repeated-ray contribution, no averaging over polarizations,
and no residual factor of six. -/
theorem cubic_packet (e : Catalog) (s : Finset Site) (u : Site → Fin 2 → ℝ) :
    cubic (packet s u) = ∑ g ∈ cutoff e s, triadValue g.val u := by
  rw [packet,cubic_covered e s (wave u) (wave_covered e u)]
  exact sum_congr rfl fun g _ => triad_eq g.val u

theorem cubic_quadrature (e : Catalog) (s : Finset Site) (u : Site → Fin 2 → ℝ) :
    cubic (packet s u) = ∑ g ∈ cutoff e s, V g.val *
      (u g.val.a 1 * u g.val.b 1 * u g.val.d 1 - u g.val.a 0 * u g.val.b 0 * u g.val.d 1 +
        u g.val.a 0 * u g.val.b 1 * u g.val.d 0 + u g.val.a 1 * u g.val.b 0 * u g.val.d 0) := by
  rw [cubic_packet e s u]
  exact sum_congr rfl fun g _ => triad_signs g.val u

theorem physical_wave (u : Site → Fin 2 → ℝ) (x : Site) : PhysicalTT (wave u x) := by
  have step (i : Fin 2) : PhysicalTT (u x i • planeMode x (TensorForm.shift i)) := by
    have h : TT x.1.val (u x i • pol x.1.val x.2) := by
      obtain ⟨hs,ht,hn⟩ := pol_tt (forward_ne x.1.property) x.2
      refine ⟨fun j k => ?_,?_,fun j => ?_⟩
      · simp only [Pi.smul_apply,hs j k]
      · simp only [diag,Pi.smul_apply,← Finset.smul_sum]
        rw [show ∑ j, pol x.1.val x.2 j j = 0 from ht,smul_zero]
      · simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ (u x i),← mul_sum,hn j,mul_zero]
    have t : u x i • planeMode x (TensorForm.shift i) =
        tensor x.1.val (u x i • pol x.1.val x.2) (TensorForm.shift i) := by
      funext j k
      simp only [planeMode,tensor,Pi.smul_apply,smul_eq_mul,smul_smul]
    rw [t]
    exact PhysicalTT.mode h _
  rw [wave,Fin.sum_univ_two]
  exact (step 0).add (step 1)

theorem physical_packet (s : Finset Site) (u : Site → Fin 2 → ℝ) : PhysicalTT (packet s u) := by
  unfold packet
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨fun _ _ => rfl,by simp [pair],by ext; simp [divT]⟩
  | @insert x s hx ih =>
    rw [sum_insert hx]
    exact (physical_wave u x).add ih

theorem packet_limit (e : Catalog) (s : Finset Site) (u : Site → Fin 2 → ℝ) (l : ℝ) :
    Tendsto (fun t : ℝ => (sample l (packet s u) t -
        t^2 * (Real.exp l * quadratic (packet s u))) / t^3)
      (𝓝[≠] 0) (𝓝 (Real.exp l * ∑ g ∈ cutoff e s, triadValue g.val u)) := by
  rw [← cubic_packet]
  exact sample_limit (physical_packet s u) l

#print axioms triad_eq
#print axioms triad_signs
#print axioms cubic_packet
#print axioms cubic_quadrature
#print axioms packet_limit
end Collinear
end ADM.Quantum.EinsteinVertex
