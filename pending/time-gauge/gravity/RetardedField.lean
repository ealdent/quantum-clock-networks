import ConformalADM
import ChernTopSmooth
import HalfLapseOperators

/-! # Local variation produced by the scalar half-density probe

The density F is the product of the half-lapse and the probe smearing.
The comparison to the quantum commutator is made in RetardedSymbol.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

def c (f : R) : L := region.constant f
def weight : L := constR L (-1/8) * scalar * metric.w
def chi (f : R) : L := c f * weight
def psi (f : R) : L := c f * metric.w
def direction (f : R) : J → L := pack (fun i j => 2 * chi f * metric.q i j, psi f)

theorem c_mul (f g : R) : c (f*g) = c f * c g := map_mul _ _ _
theorem c_one : c 1 = 1 := map_one _
theorem read_c (z : Q) (f : R) : region.read z (c f) = f := region.read_const z f

theorem read_direction (z : Q) (f : R) :
    region.atPoint z (direction f) =
      pack ((2 * region.read z (chi f)) • (g z).q, region.read z (psi f)) := by
  funext j
  rcases j with _ | ⟨i,k⟩
  · rfl
  · change region.read z (2 * chi f * metric.q i k) = 2 * region.read z (chi f) * (g z).q i k
    rw [map_mul,map_mul,map_ofNat,read_q]

theorem unpack_direction (z : Q) (f : R) :
    unpack (project region.flip (region.atPoint z (direction f))) =
      ((2 * region.read z (chi f)) • (g z).q, region.read z (psi f)) := by
  rw [read_direction,project_pack,unpack_pack]
  exact fun i j => congrArg ((2 * region.read z (chi f)) * ·) ((g z).sq i j)

def V (f : R) : Derivation ℝ L L where
  toFun := region.along (direction f)
  map_add' a b := region.extForm fun z => by
    rw [Region.read_along,Region.velocity_add,map_add,Region.read_along,Region.read_along]
  map_smul' r a := region.extForm fun z => by
    change region.read z (region.along (direction f) (r • a)) =
      region.read z (r • region.along (direction f) a)
    rw [Region.read_along,map_smul,Region.read_along,Algebra.smul_def r a,
      Region.velocity_mul]
    have he := region.velocity_real z (region.atPoint z (direction f)) r
    unfold constR at he
    rw [he,zero_mul,zero_add,AlgHom.commutes,Algebra.smul_def]
  map_one_eq_zero' := region.extForm fun z => by
    change region.read z (region.along (direction f) 1) = region.read z 0
    rw [Region.read_along,map_zero]
    have e := region.velocity_const z (region.atPoint z (direction f)) 1
    rwa [map_one] at e
  leibniz' a b := region.extForm fun z => by
    change region.read z (region.along (direction f) (a*b)) = region.read z
      (a * region.along (direction f) b + b * region.along (direction f) a)
    simp only [Region.read_along,Region.velocity_mul,map_add,map_mul]
    ring

theorem read_V (z : Q) (f : R) (a : L) :
    region.read z (V f a) = region.velocity z a (region.atPoint z (direction f)) :=
  region.read_along z (direction f) a

theorem V_mul (f : R) (a b : L) : V f (a*b) = V f a * b + a * V f b := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem V_space (f : R) (a : L) (i : I) :
    V f (region.space.d i a) = region.space.d i (V f a) := by
  apply region.extForm
  intro z
  rw [read_V,Region.velocity_space,Region.read_space,read_V]

theorem V_const (f : R) (c : ℝ) : V f (constR L c) = 0 := by
  apply region.extForm
  intro z
  rw [read_V,Region.velocity_real,map_zero]


theorem V_c (f g : R) : V f (c g) = 0 := by
  apply region.extForm
  intro z
  rw [read_V,c,Region.velocity_const,map_zero]

theorem V_q (f : R) (i j : I) : V f (metric.q i j) = 2 * chi f * metric.q i j := by
  apply region.extForm
  intro z
  rw [read_V,velocity_q,unpack_direction,map_mul,map_mul,map_ofNat,read_q]
  rfl

theorem V_scalar (f : R) : V f scalar = psi f := by
  apply region.extForm
  intro z
  rw [read_V,velocity_scalar,unpack_direction]

theorem V_interaction (f : R) (u : Interaction) : V f u.val = u.slope * psi f := by
  apply region.extForm
  intro z
  rw [read_V,u.field,← read_V,V_scalar,map_mul]

theorem V_v (f : R) : V f metric.v = 3 * chi f * metric.v := by
  apply region.extForm
  intro z
  rw [read_V,velocity_v,unpack_direction]
  dsimp only
  rw [dv_conformal,map_mul,map_mul,map_ofNat,read_v]

private theorem cancel_recip {A : Type} [CommRing A] (u v w x : A)
    (e : 3 * u * v * w + v * x = 0) (h : v * w = 1) : x = -(3 * u * w) := by
  linear_combination w * e - (3 * u * w + x) * h

theorem V_w (f : R) : V f metric.w = -(3 * chi f * metric.w) := by
  have e := congrArg (V f) metric.volume
  rw [V_mul,V_v,Derivation.map_one_eq_zero] at e
  exact cancel_recip (A := L) _ _ _ _ e metric.volume

theorem V_half (f : R) : V f halfDensity = 3 * half L * chi f * halfDensity := by
  apply region.extForm
  intro z
  rw [read_V,velocity_halfDensity,← read_V,V_v,halfWeight,halfDensity]
  simp only [map_mul,map_ofNat,half,AlgHom.commutes]
  ring

theorem V_lapse (f s : R) : V f (Half.lapse s) = -(3 * half L * chi f * Half.lapse s) := by
  change V f (c s * (metric.w * halfDensity)) = -(3 * half L * chi f * (c s * (metric.w * halfDensity)))
  rw [V_mul,V_c,V_mul,V_w,V_half]
  have u : (2:L) * half L = 1 := two_half (R := L)
  calc
    _ = -(3 * half L * chi f * (c s * (metric.w * halfDensity))) +
        3 * c s * chi f * metric.w * halfDensity * (2 * half L - 1) := by ring
    _ = _ := by rw [u]; ring

def jet (f : R) : Prolong region.space region.space where
  j := {
    toFun a := (a, V f a)
    map_zero' := Prod.ext rfl (map_zero (V f))
    map_add' a b := Prod.ext rfl (map_add (V f) a b) }
  mul a b := Prod.ext rfl (V_mul f a b)
  constant d := Prod.ext rfl (V_const f d)
  diff i a := Prod.ext rfl (V_space f a i)

theorem V_b (f : R) (i j : I) : V f (metric.b i j) = -(2 * chi f * metric.b i j) := by
  have h := jet_inverse metric (jet f) (chi f)
    (funext fun k => funext fun l => Prod.ext rfl (V_q f k l)) (fun _ _ => rfl)
  exact congrArg Prod.snd (congrFun (congrFun h i) j)

theorem V_dens (f : R) (i j : I) : V f (metric.dens i j) = chi f * metric.dens i j := by
  change V f (metric.v * metric.b i j) = chi f * (metric.v * metric.b i j)
  rw [V_mul,V_v,V_b]
  ring

theorem V_curvature (f : R) : V f Conformal.curvature = chi f * Conformal.curvature - 4 * lap (chi f) :=
  jet_curvature metric (jet f) (chi f)
    (funext fun i => funext fun j => Prod.ext rfl (V_q f i j))
    (fun _ _ => rfl) (Prod.ext rfl (V_v f))

#print axioms read_V
#print axioms V_scalar
#print axioms V_lapse
#print axioms V_curvature
end ADM.Quantum.Retarded
