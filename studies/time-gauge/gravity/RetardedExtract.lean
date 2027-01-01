import RetardedCoefficients
import RetardedSymbol

/-! # A principal inverse-metric response to the original half-lapse operators

Two independent matter probes are used with three freely chosen
half-lapses. They may all be specialized to the same nonzero lapse.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


def density (s a b f g : R) : L :=
  2 * Half.lapse s * c f * c g * (metric.w^2 + 8 * weight^2) * B (c a) (c b)

private theorem twice {A : Type} [CommRing A] [Algebra ℝ A] (x y : A)
    (h : x+x = y+y) : x = y := by
  linear_combination half A * h - (x-y) * (two_half (R := A))

theorem principal (u : Interaction) (Λ : ℝ) (s a b f g : R) :
    pol a b f g (fun x y => V y (V x (Half.halfU u Λ s))) = density s a b f g := by
  have h := congrArg (fun p : L => pol a b f g (fun x y => V y (V x p))) (split u Λ s)
  simp only [two_mul,map_add,pol_add,pol_geom,pol_matter,pol_local] at h
  apply twice (A := L)
  rw [h,density]
  ring

def word (u : Interaction) (Λ : ℝ) (s r t f g : R) : Wave :=
  response u Λ t g (response u Λ r f (Half.halfH u Λ s seed))

theorem word_eq (u : Interaction) (Λ : ℝ) (s r t f g : R) :
    word u Λ s r t f g = atom (V (t*g) (V (r*f) (Half.halfU u Λ s))) := by
  rw [word,Half.halfH_seed,response_atom,response_atom]

def difference (u : Interaction) (Λ : ℝ) (s r t a b f g : R) : Wave :=
  word u Λ s r t (a*f) (b*g) + word u Λ s r t (b*f) (a*g) -
    word u Λ s r t (a*b*f) g - word u Λ s r t f (a*b*g)

theorem atom_sub (a b : L) : atom (a-b) = atom a - atom b :=
  map_sub atomLinear a b

theorem polarization (u : Interaction) (Λ : ℝ) (s r t a b f g : R) :
    difference u Λ s r t a b f g = atom (density s a b (r*f) (t*g)) := by
  simp only [difference,word_eq,← principal u Λ,pol,atom_sub,atom_add]
  rw [mul_left_comm r a f,mul_left_comm r b f,mul_left_comm r (a*b) f,
    mul_left_comm t a g,mul_left_comm t b g,mul_left_comm t (a*b) g]

theorem read_B (z : Q) (a b : R) :
    region.read z (B (c a) (c b)) =
      (ADM.Quantum.g z).v * chart.dir ((ADM.Quantum.g z).metricShift 1 a) b := by
  simp only [B,Electric.Chart.dir,flux,Metric.dens,Metric.metricShift,Metric.wedge,applyVec,
    grad,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,map_mul,map_sum,read_v,read_b,
    Region.read_space,read_c,Finset.mul_sum,Finset.sum_mul,Derivation.map_one_eq_zero,
    one_mul,mul_zero,sub_zero,mul_assoc]

/-- The exact local coefficient, including its scalar-field dependence. -/
theorem density_at (z : Q) (x : Point) (s a b f g : R) :
    eval x (region.read z (density s a b f g)) =
      2 * eval x s * eval x f * eval x g * (eval x (region.read z Half.factor))^3 *
      (1 + eval x (phi z)^2 / 8) * eval x (chart.dir ((ADM.Quantum.g z).metricShift 1 a) b) := by
  have he := congrArg (eval x) (congrArg (region.read z) Half.factor_sq)
  have hv := congrArg (eval x) (ADM.Quantum.g z).volume
  simp only [map_pow,read_w,map_mul,map_one] at he hv
  simp only [density,weight,Half.read_lapse,map_mul,map_pow,map_add,map_ofNat,
    read_c,read_B,read_scalar,read_w,constR,AlgHom.commutes]
  rw [show algebraMap ℝ ℝ (-1/8) = -1 / 8 from rfl,← he]
  rw [← he] at hv
  linear_combination (2 * eval x s * eval x f * eval x g * (eval x (region.read z Half.factor))^3 *
      (1 + eval x (phi z)^2 / 8) * eval x (chart.dir ((ADM.Quantum.g z).metricShift 1 a) b)) * hv

#print axioms principal
#print axioms word_eq
#print axioms polarization
#print axioms read_B
#print axioms density_at
end ADM.Quantum.Retarded
