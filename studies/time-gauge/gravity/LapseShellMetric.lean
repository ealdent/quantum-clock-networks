import LapseShellAuto

/-! # Positive metric specialization with a single state moment -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TorusSpace Quantum Quantum.LocalHessian
open Quantum.LatticeTT (mean_product d_sine d_cosine phase_quarter)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
namespace Torus

namespace Smooth
open Wheeler
open scoped Matrix

private theorem mean_positive (a : R) (ha : ∀ x, 0 ≤ eval x a) : 0 ≤ avg a := by
  by_cases he : ∃ x, 0 < eval x a
  · obtain ⟨x,hx⟩ := he
    exact (avg_pos_of_point _ ha x hx).le
  push_neg at he
  have h : a = 0 := eval_ext fun x => by rw [map_zero]; exact le_antisymm (he x) (ha x)
  rw [h,map_zero]

theorem vol_positive (z : Q) : (vol z).Positive := by
  intro p hp
  exact mean_positive (p*(g z).v) fun x => by
    rw [map_mul]
    exact mul_nonneg (hp x) (g_positive z x).le

private theorem entry {A : Matrix I I ℝ} (h : A.PosSemidef) (i j : I) :
    |A i j| ≤ ∑ a, A a a := by
  have hh (x : I → ℝ) : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by simpa only [star_trivial] using h.2 x
  let e (i : I) := (Pi.single i (1:ℝ) : I → ℝ)
  have hd (i : I) : 0 ≤ A i i := by
    have kt := hh (e i)
    rw [show e i = Pi.single i (1:ℝ) from rfl,Matrix.mulVec_single_one,
      single_dotProduct,one_mul] at kt
    exact kt
  have ht (i : I) : A i i ≤ ∑ a, A a a :=
    Finset.single_le_sum (f:=fun a => A a a) (fun a _ => hd a) (Finset.mem_univ i)
  have hp := hh (e i + e j)
  have hm := hh (e i - e j)
  have hs : A j i = A i j := by simpa only [star_trivial] using h.1.apply i j
  simp only [e,Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_single_one,
    add_dotProduct,sub_dotProduct,single_dotProduct,Pi.add_apply,Pi.sub_apply,one_mul,
    Matrix.col_apply] at hp hm
  rw [abs_le]
  constructor <;> linarith only [ht i,ht j,hp,hm,hs]

theorem weight_positive (z : Q) : (weight z).Positive := by
  let t := ∑ i, (g z).b i i * (g z).v
  have ht : (weight z).trace = avg t := by
    unfold t
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      change avg (1 * _) = _
      rw [one_mul]
  have hb (x : Point) (i j : I) :
      |eval x ((g z).b i j * (g z).v)| ≤ eval x t := by
    simp only [t,map_sum,map_mul,abs_mul,abs_of_pos (g_positive z x),←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (entry (inverse_positive z x).posSemidef i j)
      (g_positive z x).le
  unfold Flux.Positive
  rw [ht]
  refine ⟨mean_positive _ fun x => (abs_nonneg _).trans (hb x 0 0),?_⟩
  intro i j p B hp
  have hz (x : Point) : |eval x (p * ((g z).b i j * (g z).v))| ≤ eval x (B • t) := by
    rw [map_mul,abs_mul,map_smul,smul_eq_mul]
    exact mul_le_mul (hp x) (hb x i j) (abs_nonneg _) ((abs_nonneg _).trans (hp x))
  let d := p * ((g z).b i j * (g z).v)
  change |avg d| ≤ avg t * B
  have hu := mean_positive (B • t - d) fun x => by
    rw [map_sub]
    exact sub_nonneg.mpr (abs_le.mp (hz x)).2
  have hl := mean_positive (B • t + d) fun x => by
    rw [map_add,add_comm]
    exact neg_le_iff_add_nonneg.mp (abs_le.mp (hz x)).1
  rw [map_add,map_smul,smul_eq_mul] at hl
  rw [map_sub,map_smul,smul_eq_mul] at hu
  rw [abs_le]
  constructor <;> linarith

open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem metric {u : Study R (State μ F)} (σ : Ω → Q)
    (hx : u.ψ.val ≠ 0) (h : Position u (vol ∘ σ))
    (hv : Integrable (fun z => Motion.L (g (σ z)).v ^ 2 * ρ u.ψ.val z) μ)
    (hs : u.Symmetric modes) {κ : ℝ} (hκ : κ ≠ 0)
    (hk : Position.Symbol κ u (vol ∘ σ)) (hl : u.Local modes)
    {β : ℝ} (D : Shift u (vol ∘ σ) (weight ∘ σ) β)
    (hh : ∀ N, Study.Pulse modes N → ∀ p q, u.form N p q = D.paired N p q) : False :=
  obstruction hx h (fun z => vol_positive (σ z)) (fun z => weight_positive (σ z))
    hv hs hκ hk hl D hh

end Smooth
end Torus
#print axioms Torus.Smooth.vol_positive
#print axioms Torus.Smooth.weight_positive
#print axioms Torus.Smooth.metric
end ADM.LapseShell
