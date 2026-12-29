import ADMPalatini

/-!
# First variation of the ADM plus scalar density

The canonical coordinate is qᵢⱼ and the momentum Pⁱʲ has weight one.
The corresponding scalar variables are φ,ρ. We set 16πG=1. A direction
T records δq with both indices raised. All products of jets use the
dual-number multiplication from ADMPalatini. No field equation is used.
-/
noncomputable section
namespace ADM
open Finset
variable {R : Type} [CommRing R]

def outer (x y : Vec R) : Tensor R := fun i j => x i * y j

theorem pair_outer (A : Tensor R) (x y : Vec R) :
    pair A (outer x y) = dot x (applyVec A y) := by
  simp only [pair, outer, dot, applyVec, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def outerJ (x y : Vec (Jet R)) : Tensor (Jet R) := fun i j => x i ⋆ y j

def actJ (A B : Tensor (Jet R)) : Tensor (Jet R) := fun i j => ∑ k, A i k ⋆ B k j

theorem actJ_eq (A B D E : Tensor R) :
    actJ (jetT A D) (jetT B E) = jetT (act A B) (act D B + act A E) := by
  ext i j <;> simp only [actJ, jetT, jetMul, Prod.fst_sum, Prod.snd_sum, act, Pi.add_apply,
    sum_add_distrib]

def loweredChange (q P h D : Tensor R) :=
  act h (act P (transpose q)) + act q (act D (transpose q) + act P (transpose h))

theorem lowered_eq (q P h D : Tensor R) :
    actJ (jetT q h) (actJ (jetT P D) (transpose (jetT q h))) =
      jetT (both q P) (loweredChange q P h D) := by
  change actJ (jetT q h) (actJ (jetT P D) (jetT (transpose q) (transpose h))) = _
  rw [actJ_eq, actJ_eq, both_act]
  rfl

theorem zero_act (A : Tensor R) : act 0 A = 0 := by ext i j; simp [act]
theorem act_zero (A : Tensor R) : act A 0 = 0 := by ext i j; simp [act]
theorem pair_zero (A : Tensor R) : pair A 0 = 0 := by simp [pair]
theorem zero_pair (A : Tensor R) : pair 0 A = 0 := by rw [pair_comm, pair_zero]

theorem lowered_zero (q P D : Tensor R) : loweredChange q P 0 D = both q D := by
  have z : transpose (0 : Tensor R) = 0 := rfl
  rw [loweredChange, zero_act, z, act_zero, zero_add, add_zero, both_act]

theorem lowered_scale (q P h : Tensor R) (M : R) :
    loweredChange q P (M • h) 0 = M • loweredChange q P h 0 := by
  have e : transpose (M • h) = M • transpose h := rfl
  rw [loweredChange, loweredChange, zero_act, zero_add, zero_add, scale_act, e,
    act_scale, act_scale, smul_add]

/-- λ is the coefficient of the squared momentum trace in the
Hamiltonian. The Einstein value in three dimensions is 1/2.
A and B multiply the scalar momentum and gradient squares. -/
structure Coupling where
  lam : ℝ
  A : ℝ
  B : ℝ
  Λ : ℝ

/-- The field V and its derivative Vφ describe a local potential V(φ).
They cancel from the normal bracket even if left as independent data. -/
structure State (R : Type) where
  P : Tensor R
  sym : Sym P
  φ : R
  ρ : R
  V : R
  Vφ : R

variable [Algebra ℝ R] {C : Chart R}

def constR (R : Type) [CommRing R] [Algebra ℝ R] (x : ℝ) := algebraMap ℝ R x

theorem d_const (C : Chart R) (i : I) (x : ℝ) : C.d i (constR R x) = 0 :=
  Derivation.map_algebraMap _ _

theorem grad_const (C : Chart R) (x : ℝ) : grad C (constR R x) = 0 :=
  funext fun i => d_const C i x

namespace Metric
variable (g : Metric C) (z : State R) (p : Coupling)

def dv (T : Tensor R) := half R * g.v * pair g.q T
def dw (T : Tensor R) := -(half R * g.w * pair g.q T)

/-- The variations of metric and inverse preserve their inverse relation. -/
theorem inverse_change (T : Tensor R) :
    act (-T) g.q + act g.b (both g.q T) = 0 := by
  have neg : act (-T) g.q = -act T g.q := by
    ext i j
    simp [act]
  rw [neg, both_act, ← act_assoc g.b g.q, g.inverse, delta_act, sym_transpose g.sq, neg_add_cancel]

theorem reciprocal_change (T : Tensor R) : g.dv T * g.w + g.v * g.dw T = 0 := by
  unfold dv dw
  ring

/-- Check the linearized volume compatibility equation as well. -/
theorem volume_change {T : Tensor R} (h : Sym T) (k : I) :
    C.d k (g.dv T) = g.dv T * trace g.G k + g.v * trace (g.change T) k := by
  simp only [dv, Derivation.leibniz, smul_eq_mul, d_half, g.parallel, ← g.change_trace h k,
    trace, diag, slice]
  linear_combination (g.v * ∑ i, g.change T i k i) * (two_half (R := R))

def tau := pair g.q z.P

def kinetic := pair z.P (both g.q z.P) - constR R p.lam * (g.tau z) ^ 2

def ric := pair g.b (ricci C g.G)
def normGrad := pair g.b (outer (grad C z.φ) (grad C z.φ))

/-- Unsmeared Hamiltonian density, including the curvature and scalar gradients. -/
def energy :=
  g.w * g.kinetic z p + g.v * (2 * constR R p.Λ + z.V - g.ric) +
    half R * (constR R p.A * g.w * z.ρ ^ 2 + constR R p.B * g.v * g.normGrad z)

def H (L : Integral C) (N : R) := L.avg (N * g.energy z p)

/-- Evaluate the same second-order density to first order along
δqᵢⱼ=qᵢₖqⱼₗTᵏˡ, δP=D, δφ=a, δρ=r. The connection and spatial
gradients are varied before taking the antisymmetric combination. -/
def energyJet (T D : Tensor R) (a r : R) : Jet R :=
  let q := jetT g.q (both g.q T)
  let b := jetT g.b (-T)
  let v := (g.v, g.dv T)
  let w := (g.w, g.dw T)
  let P := jetT z.P D
  let V := (z.V, z.Vφ * a)
  let ρ := (z.ρ, r)
  let s := fun i => jetD C i (z.φ, a)
  let τ := jetPair q P
  let K := jetPair P (actJ q (actJ P (transpose q))) - (constR R p.lam, 0) ⋆ τ ⋆ τ
  let curvature := jetPair b (jetRicci C (jetG g.G (g.change T)))
  w ⋆ K + v ⋆ ((2 * constR R p.Λ, 0) + V - curvature) +
    (half R, 0) ⋆ ((constR R p.A, 0) ⋆ w ⋆ ρ ⋆ ρ +
                     (constR R p.B, 0) ⋆ v ⋆ jetPair b (outerJ s s))

def dK (T D : Tensor R) :=
  pair D (both g.q z.P) + pair z.P (loweredChange g.q z.P (both g.q T) D) -
    2 * constR R p.lam * g.tau z * (pair (both g.q T) z.P + pair g.q D)

/-- Terms depending only on the values of the variations. -/
def localPart (T D : Tensor R) (a r : R) :=
  g.dw T * g.kinetic z p + g.w * g.dK z p T D +
  g.dv T * (2 * constR R p.Λ + z.V - g.ric) +
  g.v * (z.Vφ * a + pair T (ricci C g.G)) +
  half R * (constR R p.A * (g.dw T * z.ρ ^ 2 + 2 * g.w * z.ρ * r) +
    constR R p.B * (g.dv T * g.normGrad z -
      g.v * pair T (outer (grad C z.φ) (grad C z.φ))))

/-- All dependence on spatial derivatives of the variations is displayed. -/
def first (T D : Tensor R) (a r : R) :=
  g.localPart z p T D a r - pair g.dens (ricciChange C g.G (g.change T)) +
  constR R p.B * g.v * dot (grad C a) (applyVec g.b (grad C z.φ))

theorem energy_expansion (T D : Tensor R) (a r : R) :
    g.energyJet z p T D a r = (g.energy z p, g.first z p T D a r) := by
  have so :
      outerJ (fun i => jetD C i (z.φ, a)) (fun i => jetD C i (z.φ, a)) =
      jetT (outer (grad C z.φ) (grad C z.φ))
        (outer (grad C a) (grad C z.φ) + outer (grad C z.φ) (grad C a)) := rfl
  have ng (A : Tensor R) : pair (-T) A = -pair T A := by simp [pair]
  have dn (A : Tensor R) : pair g.dens A = g.v * pair g.b A := by
    rw [dens, pair_comm, pair_mul, pair_comm]
  simp only [energyJet, so, lowered_eq, ricci_variation _ _ g.torsion, jetPair_eq,
    jetMul, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, ng,
    energy, kinetic, tau, normGrad, ric, first, localPart, dK, dn, pair_add, pair_outer,
    dot_sym g.sb (grad C z.φ) (grad C a)]
  rw [Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add]
  refine ⟨by ring, ?_⟩
  linear_combination (constR R p.B * g.v * dot (grad C a) (applyVec g.b (grad C z.φ))) *
    (two_half (R := R))

end Metric
#print axioms Metric.inverse_change
#print axioms Metric.reciprocal_change
#print axioms Metric.volume_change
#print axioms Metric.energy_expansion
end ADM
