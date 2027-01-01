import ConformalBase

/-! # Local trace variation of the Einstein density

The inverse metric, connection, Ricci variation and Palatini identity
are evaluated in the algebra of local coefficients.
-/
noncomputable section
namespace ADM.Quantum.Conformal
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000


section Generic
variable {A : Type} [CommRing A] [Algebra ℝ A] {C : Chart A} (m : Metric C)

theorem d_two (D : Derivation ℝ A A) : D 2 = 0 := by
  rw [← one_add_one_eq_two,map_add,Derivation.map_one_eq_zero,zero_add]

theorem d_four (D : Derivation ℝ A A) : D 4 = 0 := by
  rw [show (4:A) = 2+2 by ring,map_add,d_two,zero_add]

theorem metric_sym (f : A) : Sym ((2*f) • m.b) :=
  fun i j => congrArg ((2*f) * ·) (m.sb i j)

/-- Pointwise flux of the Palatini boundary term under δq = 2 f q. -/
theorem current_conformal (f : A) :
    m.current (m.change ((2*f) • m.b)) =
      (-(4:A)) • applyVec m.dens (grad C f) := by
  have div : m.divCov m.b = 0 := by ext i; simp [Metric.divCov,m.cov_inverse]
  have hg : grad C (2 * f) = (2:A) • grad C f := by
    funext i
    simp only [grad,Derivation.leibniz,Pi.smul_apply,smul_eq_mul,
      d_two,mul_zero,add_zero]
  rw [m.current_change (metric_sym m f),Invariant.trace_grad,m.div_cov_scale m.sb,
    div,smul_zero,zero_add,hg,apply_mul,apply_mul,apply_mul,Metric.dens,scale_apply]
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem palatini_conformal (f : A) :
    m.v * pair m.b (ricciChange C m.G (m.change ((2*f) • m.b))) =
      -(4 * C.div (applyVec m.dens (grad C f))) := by
  rw [← scale_pair,← Metric.dens,m.palatini,current_conformal]
  simp only [Electric.Chart.div,Pi.smul_apply,smul_eq_mul,Derivation.leibniz,
    map_neg,d_four,mul_zero,add_zero,neg_mul,Finset.sum_neg_distrib,Finset.mul_sum]

theorem jet_inverse (P : Prolong C C) (f : A)
    (hq : P.tensor m.q = jetT m.q ((2*f) • m.q))
    (hb : ∀ i j, (P.j (m.b i j)).1 = m.b i j) :
    P.tensor m.b = jetT m.b (-((2*f) • m.b)) := by
  have h : P.tensor m.q = jetT m.q (both m.q ((2*f) • m.b)) := by
    rw [both_mul,m.lower_inverse,hq]
  exact P.inverse_j m m h hb

theorem jet_curvature (P : Prolong C C) (f : A)
    (hq : P.tensor m.q = jetT m.q ((2*f) • m.q))
    (hb : ∀ i j, (P.j (m.b i j)).1 = m.b i j)
    (hv : P.j m.v = (m.v,3*f*m.v)) :
    (P.j (m.v * m.ric)).2 =
      f * (m.v * m.ric) - 4 * C.div (applyVec m.dens (grad C f)) := by
  have h : P.tensor m.q = jetT m.q (both m.q ((2*f) • m.b)) := by
    rw [both_mul,m.lower_inverse,hq]
  have hi := P.inverse_j m m h hb
  have hG := P.connection_j m m (metric_sym m f) h hi
  have neg (B D : Tensor A) : pair (-B) D = -pair B D := by simp [pair]
  rw [Metric.ric,P.mul,hv,P.pair_j,hi,P.ricci_j,hG,
    ricci_variation _ _ m.torsion,jetPair_eq,neg,scale_pair]
  dsimp only [jetMul]
  rw [mul_add m.v,palatini_conformal]
  ring

end Generic

def prolong (f : L) : Prolong region.space region.space where
  j := {
    toFun a := (a, Z f a)
    map_zero' := Prod.ext rfl (map_zero (Z f))
    map_add' a b := Prod.ext rfl (map_add (Z f) a b) }
  mul a b := Prod.ext rfl (Z_mul f a b)
  constant c := Prod.ext rfl (Z_const f c)
  diff i a := Prod.ext rfl (Z_space f a i)

theorem Z_b (f : L) (i j : I) : Z f (metric.b i j) = -(2 * f * metric.b i j) := by
  have h := jet_inverse metric (prolong f) f
    (funext fun k => funext fun l => Prod.ext rfl (Z_q f k l)) (fun _ _ => rfl)
  exact congrArg Prod.snd (congrFun (congrFun h i) j)

theorem Z_dens (f : L) (i j : I) : Z f (metric.dens i j) = f * metric.dens i j := by
  change Z f (metric.v * metric.b i j) = f * (metric.v * metric.b i j)
  rw [Z_mul,Z_v,Z_b]
  ring

def curvature : L := metric.v * metric.ric
def flux (a : L) : Vec L := applyVec metric.dens (grad region.space a)
def lap (a : L) : L := region.space.div (flux a)

theorem Z_curvature (f : L) : Z f curvature = f * curvature - 4 * lap f :=
  jet_curvature metric (prolong f) f
    (funext fun i => funext fun j => Prod.ext rfl (Z_q f i j))
    (fun _ _ => rfl) (Prod.ext rfl (Z_v f))

#print axioms current_conformal
#print axioms palatini_conformal
#print axioms jet_curvature
#print axioms Z_b
#print axioms Z_dens
#print axioms Z_curvature
end ADM.Quantum.Conformal
