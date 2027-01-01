import GraphKinematicsSandwich
import LapseShellMatch

/-! # Volume tests on the constructed operators, without any chart markers -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

open TorusSpace MeasureTheory LapseShell LapseShell.Torus LapseShell.Torus.Face
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {D Ω : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [MeasurableSpace Ω] {μ : Measure Ω} {s : Positions D (Lp ℂ 2 μ)}

/-- Only the real volume generators, their symbol contractions and the
pointwise realization of their products are specified. -/
structure VolumeSector (s : Positions D (Lp ℂ 2 μ)) where
  v : Ω → Volume
  P : R → D
  Γ : R → Tensor D
  W : R → s.Potential
  T : R → s.Operator
  κ : ℝ
  nonzero : κ ≠ 0
  develops : ∀ N, s.Develops (Γ N) (W N) (T N)
  real : ∀ p, star (P p) = P p
  total : ∀ p, s.Total (P p)
  value : ∀ p b, ∀ᵐ z ∂μ, s.J (P p*b) z = ((v z).A p:ℂ)*s.J b z
  diagonal : ∀ p, (Γ L₀).G (P p) (P p) =
      (((-3/8:ℝ)*κ:ℝ):ℂ) • P (L₀*(p*p))
  contracted : ∀ p l, M₀*p = L₀*l →
      ∀ b, (Γ M₀).G (P p) b = (Γ L₀).G (P l) b

namespace VolumeSector
variable (c : VolumeSector s) (a : D)

def study : Study R (Lp ℂ 2 μ) where
  D := LinearMap.range s.J
  ψ := s.insertion a
  H := c.T
  F p := s.position (c.P p)
  keeps p := by
    change s.position (c.P p) (s.J a) ∈ LinearMap.range s.J
    rw [s.insert_position]
    exact LinearMap.mem_range_self _ _

theorem mark (p : R) : (c.study a).F p (c.study a).ψ.val = s.J (c.P p * a) :=
  s.insert_position _ _

theorem hit (N p : R) : (c.study a).hit N p = c.T N (s.insertion (c.P p * a)) :=
  congrArg (c.T N) (Subtype.ext (c.mark a p))

def Ready := ∀ N : R, s.Score (c.Γ N) (star a)

theorem seed_ready : c.Ready 1 := by
  intro N
  simpa only [star_one,map_one] using s.score_const (c.Γ N) 1

theorem back (ha : c.Ready a) (N p : R) :
    s.Product (c.P p) (c.T N (s.insertion a)) ((c.study a).base N p) :=
  s.output_position (c.develops N) (ha N) _

theorem probe (ha : c.Ready a) : Probe line (c.study a) c.v where
  mark p := by
    rw [c.mark]
    exact c.value p a
  back N _ p := s.pointwise (c.value p) (c.total p) (c.back a ha N p)

theorem matched (ha : c.Ready a) : Coincide (c.study a) := by
  intro p l he
  rw [Study.velocity,Study.velocity,c.hit,c.hit]
  apply s.local_current (c.Γ M₀) (c.W M₀) (c.develops M₀) (c.develops L₀)
    (c.P p) (c.P l) _ a (c.back a ha M₀ p) (c.back a ha L₀ l)
  rw [c.real,c.real]
  exact c.contracted p l he

theorem average (p : R) :
    (⟪s.J a,s.J (c.P p*a)⟫_ℂ).re = ∫ z, (c.v z).A p * ρ (s.J a) z ∂μ := by
  rw [L2.inner_def]
  refine (integral_re (L2.integrable_inner (𝕜:=ℂ) (s.J a) (s.J (c.P p*a)))).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [c.value p a] with z hz
  have hi : (⟪s.J a z,s.J a z⟫_ℂ).re = ρ (s.J a) z := inner_self_eq_norm_sq (𝕜:=ℂ) (s.J a z)
  change (⟪s.J a z,s.J (c.P p*a) z⟫_ℂ).re = _
  rw [hz,←smul_eq_mul,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,hi]

theorem law (ha : c.Ready a) : Probe.Law line (c.study a) c.v c.κ := by
  intro p
  change realPair ((c.study a).velocity L₀ p) _ = _
  rw [Study.velocity,c.mark,c.hit,realPair,s.square (c.develops L₀) (c.real p)
    a (c.back a ha L₀ p),c.diagonal,smul_mul_assoc,map_smul,inner_smul_right,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,c.average]
  rfl

end VolumeSector
#print axioms VolumeSector.matched
#print axioms VolumeSector.probe
#print axioms VolumeSector.law
end ADM.GraphKinematics
