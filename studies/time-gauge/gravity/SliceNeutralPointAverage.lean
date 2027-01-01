import SliceNeutralPointMetric

/-! # The three conserved torus characters average exactly the three spatial coordinates -/
noncomputable section
namespace ADM.Slice.NeutralPoint
open Quantum Filter Set MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusSpace (R Point eval axis avg avg_apply avg_translate translate eval_translate)
open TorusAtlas (Atlas Ball weaken cutoff includeFinite project)
open TorusAtlas.Clip (Window Labels domain data data_mem time time_mem compact compactSet
  mem_compactSet compact_subset uniform_sections)
open LatticeChart (shifted shifted_scale shifted_add shifted_delta)
open AntiWick (Invariant turn)
open AntiWick.Infinite (neutral physical operator Space End)
open AntiWick.Infinite.Packet (circle orbit orbit_bound orbit_continuous orbit_invariant husimi husimi_orbit)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1400000
variable {s c a : ℝ} {u : Atlas s c}

/-- Position-field equivariance. The three rotations are the actual character action. -/
def Equivariant (q : Labels → R) : Prop :=
  ∀ j : I, ∀ τ : ℝ, ∀ z, q (turn (AntiWick.Infinite.component j) τ z) = translate (τ • axis j) (q z)

theorem orbit_eval {q : Labels → R} (he : Equivariant q) (x : Point) (z : Labels) :
    orbit (fun y => eval x (q y)) z = avg (q z) := by
  have coords (a b c : ℝ) :
      x + c • axis 2 + b • axis 1 + a • axis 0 = ![a,b,c] + x := by
    funext k
    fin_cases k <;> simp [axis] <;> ring
  rw [← avg_translate x,avg_apply]
  unfold Equivariant at he
  simp only [orbit,circle,he,eval_translate,coords,intervalIntegral.integral_const_mul]
  ring

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ)

/-- The unreduced spatial average, before anti-Wick quantization. -/
def mean (i k : I) (z : Labels) := avg (SymbolMetric.metric β ρ w h t z i k)

theorem orbit_value (x : Point) (i k : I) :
    orbit (value β ρ w h t x i k) = mean β ρ w h t i k := by
  funext z
  apply orbit_eval (q:=fun z => SymbolMetric.metric β ρ w h t z i k)
  intro j τ y
  exact congrArg (fun q : Tensor R => q i k) (metric_turn β ρ w h t j τ y)

theorem mean_cont (i k : I) : Continuous (mean β ρ w h t i k) := by
  rw [← orbit_value β ρ w h t 0]
  exact orbit_continuous (value_cont β ρ w h t 0 i k)

theorem mean_bounded (i k : I) : ∃ C : ℝ, ∀ z, |mean β ρ w h t i k z| ≤ C := by
  obtain ⟨C,hC⟩ := value_bounded β ρ w h t 0 i k
  rw [← orbit_value β ρ w h t 0]
  exact ⟨C,orbit_bound hC⟩

theorem mean_invariant (i k j : I) :
    Invariant (AntiWick.Infinite.component j) (mean β ρ w h t i k) := by
  intro τ z
  rw [mean,metric_turn,mean]
  exact avg_translate _ _

/-- Coefficients in the marked, orthonormal trace-free basis, normalized by the
  prescribed scale of this time slice. No pointwise division by a fluctuating trace. -/
def weight (s a t : ℝ) (j : Fin 5) (i k : I) : ℝ :=
  (a⁻¹ / Real.exp (2 * time s a (s+t))) * TorusModuli.matrix (Pi.single j 1) i k

theorem weighted_mean (j : Fin 5) (z : Labels) :
    (∑ i, ∑ k, weight s a t j i k * mean β ρ w h t i k z) =
      SymbolMetric.symbol β ρ w j h t z := by
  have hn : TorusAtlas.Homogeneous.scaleSquared (SymbolMetric.metric β ρ w h t z) =
      Real.exp (2*time s a (s+t)) :=
    TorusAtlas.Homogeneous.scale_exact (w.inside _ (data_mem β ρ w.pos
      (time_mem w.pos s (s+t)) _ _))
  rw [SymbolMetric.symbol,TorusAtlas.Homogeneous.reading,hn]
  simp only [mean,weight,TorusModuli.basis,TorusModuli.uniform,pair,map_sum,
    smul_mul_assoc,one_mul,map_smul,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  ring

#print axioms orbit_eval
#print axioms orbit_value
#print axioms weighted_mean
end ADM.Slice.NeutralPoint
