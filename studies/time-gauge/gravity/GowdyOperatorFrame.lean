import GowdyOperatorOrdering

/-!
# Bridge from finite polarized Gowdy reconstruction to ordered quadratures
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Renorm
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

variable {ι α A : Type*} [Ring A] [Algebra ℝ A]
  {s a b t : ℝ}

/-- Initial data at area one. At zero frequency this prescription sets both
data to zero. The homogeneous mode is kept outside the fluctuation tower. -/
def initialQ (B : Back.Frame ι) (s : ℝ) (Q P : ι → A) (i : ι) :=
  position (B.freq i) s 1 (Q i) (P i)

def initialP (B : Back.Frame ι) (s : ℝ) (Q P : ι → A) (i : ι) :=
  canonical (B.freq i) s 1 (Q i) (P i)

theorem frame_position (B : Back.Frame ι) (s : ℝ) (Q P : ι → A) (i : ι) (ht : 0 < t) :
    B.position (initialQ B s Q P) (initialP B s Q P) t i =
      position (B.freq i) s t (Q i) (P i) := by
  simp only [Back.Frame.position,Back.Frame.evolve,initialQ,initialP,position,canonical,
    linearPair,smul_add,smul_smul]
  rw [((UV.launch (B.freq i) s 1 0).transfer ht).1,
    ((UV.launch (B.freq i) s 0 1).transfer ht).1]
  simp only [div_eq_mul_inv]
  module

theorem frame_velocity (B : Back.Frame ι) (s : ℝ) (Q P : ι → A) (i : ι) (ht : 0 < t) :
    B.velocity (initialQ B s Q P) (initialP B s Q P) t i =
      velocity (B.freq i) s t (Q i) (P i) := by
  simp only [Back.Frame.velocity,Back.Frame.evolve,initialQ,initialP,position,canonical,
    velocity,linearPair,smul_add,smul_smul]
  rw [((UV.launch (B.freq i) s 1 0).transfer ht).2,
    ((UV.launch (B.freq i) s 0 1).transfer ht).2]
  simp only [div_eq_mul_inv,mul_inv_rev]
  module

variable [Fintype ι] [Fintype α]

theorem frame_sum (B : Back.Frame ι) (q p : ι → A) (t : ℝ) :
    B.energyAt q p t = ∑ i, (t/2) • (B.velocity q p t i * B.velocity q p t i +
      (B.weight i)^2 • (B.position q p t i * B.position q p t i)) := by
  have h : (∑ i, B.rotate (B.position q p t) i * B.rotate (B.position q p t) i) =
      ∑ i, (B.weight i)^2 • (B.position q p t i * B.position q p t i) := by
    rw [← Equiv.sum_comp B.partner]
    apply Finset.sum_congr rfl
    intro i _
    rw [Back.Frame.rotate,B.flip,smul_mul_assoc,mul_smul_comm,smul_smul,sq]
  rw [Back.Frame.energyAt,h,←Finset.sum_add_distrib,Finset.smul_sum]

def unscaledEnergy (K : Back.Cutoff α) (s t : ℝ) (Q P : Back.Index α → A) : A :=
  ∑ j, ∑ d : Bool, ordered (raw (K.k j) s t) (Q (some (j,d))) (P (some (j,d)))

theorem frame_energy (K : Back.Cutoff α) (s : ℝ) (Q P : Back.Index α → A) (ht : 0 < t) :
    K.frame.energyAt (initialQ K.frame s Q P) (initialP K.frame s Q P) t =
      unscaledEnergy K s t Q P := by
  rw [frame_sum,Fintype.sum_option]
  simp only [frame_velocity _ _ _ _ _ ht,frame_position _ _ _ _ _ ht]
  have h : (t/2) • (velocity (K.frame.freq none) s t (Q none) (P none) *
      velocity (K.frame.freq none) s t (Q none) (P none) +
      (K.frame.weight none)^2 • (position (K.frame.freq none) s t (Q none) (P none) *
        position (K.frame.freq none) s t (Q none) (P none))) = 0 := by
    simp [Back.Cutoff.frame,Back.Cutoff.freq,Back.Cutoff.weight,velocity,linearPair]
  rw [h,zero_add,Fintype.sum_prod_type,unscaledEnergy]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
  have hk : 0 < (K.k j:ℝ) := by exact_mod_cast K.pos j
  rw [ordered_energy hk s ht]
  cases d <;> simp only [Back.Cutoff.frame,Back.Cutoff.freq,Back.Cutoff.weight,neg_sq]

theorem frame_mean_derivative (K : Back.Cutoff α) (s : ℝ) (Q P : Back.Index α → A)
    (L : A →ₗ[ℝ] ℝ) (ht : 0 < t) :
    HasDerivAt (fun u => L ((K.frame.packet (initialQ K.frame s Q P)
      (initialP K.frame s Q P)).meanChange u))
      (Back.period⁻¹ * L (unscaledEnergy K s t Q P)) t := by
  rw [←frame_energy K s Q P ht]
  exact K.frame.mean_derivative _ _ L ht

theorem frame_mean_interval (K : Back.Cutoff α) (s : ℝ) (Q P : Back.Index α → A)
    (L : A →ₗ[ℝ] ℝ) (ha : 0 < a) (hb : 0 < b) :
    L ((K.frame.packet (initialQ K.frame s Q P) (initialP K.frame s Q P)).meanChange b) -
      L ((K.frame.packet (initialQ K.frame s Q P) (initialP K.frame s Q P)).meanChange a) =
      Back.period⁻¹ * ∫ u in a..b, L (unscaledEnergy K s u Q P) := by
  let q := initialQ K.frame s Q P
  let p := initialP K.frame s Q P
  have hc := K.frame.energy_continuous q p L
  have hint {c d : ℝ} (hc' : 0 < c) (hd : 0 < d) :
      IntervalIntegrable (fun u => L (K.frame.energyAt q p u)) volume c d :=
    (hc.mono (fun _ hu => time_pos hc' hd hu)).intervalIntegrable
  have he : (∫ u in a..b, L (unscaledEnergy K s u Q P)) =
      ∫ u in a..b, L (K.frame.energyAt q p u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    exact congrArg L (frame_energy K s Q P (time_pos ha hb hu)).symm
  rw [K.frame.mean_energy _ _ L hb,K.frame.mean_energy _ _ L ha,he,
    ←intervalIntegral.integral_add_adjacent_intervals (hint zero_lt_one ha) (hint ha hb)]
  ring

#print axioms frame_position
#print axioms frame_velocity
#print axioms frame_sum
#print axioms frame_energy
#print axioms frame_mean_derivative
#print axioms frame_mean_interval
end ADM.Gowdy.Operator
