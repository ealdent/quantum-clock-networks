import GraphSkewMarks
import GraphCurvatureWitness

/-! # Opposite Fourier rays with different component probes -/
noncomputable section
namespace ADM.GraphKinematics.Skew
open Filter MeasureTheory Finset
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000
set_option maxRecDepth 2400

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    {s : Positions D (Lp ℂ 2 μ)} {d : D → Lp ℂ 2 μ}
    {P : Mode.Sector s d} {z a b c e : Ω → ℕ → ℂ}

open Marker

/-- Leading value and signed variation at the negative and the positive
frequencies, for two possibly distinct components. -/
structure Data (z a b c e u v f g : ℕ → ℂ) : Prop where
  norm : ∀ i, ‖z i‖ = 1
  injective : Function.Injective z
  sa : Summable a
  sb : Summable b
  sc : Summable c
  se : Summable e
  negQ : Tendsto (fun n => u n - atoms a (fun i => (z i)⁻¹) n) atTop (𝓝 0)
  negD : Tendsto (fun n => v n - atoms b (fun i => (z i)⁻¹) n) atTop (𝓝 0)
  posQ : Tendsto (fun n => f n - atoms c z n) atTop (𝓝 0)
  posD : Tendsto (fun n => g n - atoms e z n) atTop (𝓝 0)

def response (a b c e : ℕ → ℂ) (i : ℕ) := b i * c i + a i * e i

theorem Data.amplitudes {z a b c e u v f g : ℕ → ℂ} (h : Data z a b c e u v f g)
    (he : ∀ m, atoms (response a b c e) z m = 0) :
    ∀ i, b i * c i + a i * e i = 0 :=
  atoms_zero ((product_sum h.sb h.sc).add (product_sum h.sa h.se)) h.norm h.injective he

structure Rays (P : Mode.Sector s d) (z a b c e : Ω → ℕ → ℂ) where
  neg : ℕ → D
  pos : ℕ → D
  B : Ω → ℝ
  finite : ∀ p, MemLp (fun x => ‖P.ev x p‖ * B x ^ 2) 2 μ
  bound : ∀ᵐ x ∂μ, ∀ n : ℕ, ‖(n:ℂ)^6 * P.ev x (neg n)‖ ≤ B x ∧
    ‖(n:ℂ)^6 * P.ev x (pos n)‖ ≤ B x ∧ ‖(n:ℂ)^5 * P.der x (neg n)‖ ≤ B x ∧
    ‖(n:ℂ)^5 * P.der x (pos n)‖ ≤ B x
  limits : ∀ᵐ x ∂μ, Data (z x) (a x) (b x) (c x) (e x)
    (fun n : ℕ => (n:ℂ)^6 * P.ev x (neg n)) (fun n : ℕ => (n:ℂ)^5 * P.der x (neg n))
    (fun n : ℕ => (n:ℂ)^6 * P.ev x (pos n)) (fun n : ℕ => (n:ℂ)^5 * P.der x (pos n))

namespace Rays
variable (w : Rays P z a b c e)

/-- No derivative of a random spatial label is used. -/
def test (m n : ℕ) := (n:ℂ)^11 • (w.neg n * w.pos (n+m))

theorem derivative (m n : ℕ) (x : Ω) : P.der x (w.test m n) =
    ((n:ℂ)^5 * P.der x (w.neg n)) * ((n:ℂ)^6 * P.ev x (w.pos (n+m))) +
    ((n:ℂ)^6 * P.ev x (w.neg n)) * ((n:ℂ)^5 * P.der x (w.pos (n+m))) := by
  rw [test,map_smul,smul_eq_mul,P.mul]
  ring

theorem limit (m : ℕ) :
    ∀ᵐ x ∂μ, Tendsto (mean (fun n => d (w.test m n) x)) atTop
      (𝓝 (atoms (response (a x) (b x) (c x) (e x)) (z x) m)) := by
  filter_upwards [w.limits,w.bound,ae_all_iff.mpr fun n => P.variation (w.test m n)] with x h hb hv
  have hf := fun n => (hb n).2.1
  have hg := fun n => (hb n).2.2.2
  have h₁ := product_limit h.sb (twist h.sc h.norm m) h.norm h.injective h.negD
    (Curvature.offset (u:=fun k => P.ev x (w.pos k)) m 6 hf h.posQ) (Curvature.offset_bound (u:=fun k => P.ev x (w.pos k)) m 6 hf)
  have h₂ := product_limit h.sa (twist h.se h.norm m) h.norm h.injective h.negQ
    (Curvature.offset (u:=fun k => P.der x (w.pos k)) m 5 hg h.posD) (Curvature.offset_bound (u:=fun k => P.der x (w.pos k)) m 5 hg)
  have ht := h₁.add h₂
  rw [← (product_sum h.sb (twist h.sc h.norm m)).tsum_add
    (product_sum h.sa (twist h.se h.norm m))] at ht
  have he (i : ℕ) : b x i * (c x i * z x i ^ m) + a x i * (e x i * z x i ^ m) =
      response (a x) (b x) (c x) (e x) i * z x i ^ m := by unfold response; ring
  simp_rw [he] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [mean,hv,derivative,Finset.sum_add_distrib,smul_add]

end Rays

#print axioms Data.amplitudes
#print axioms Rays.derivative
#print axioms Rays.limit

end ADM.GraphKinematics.Skew
