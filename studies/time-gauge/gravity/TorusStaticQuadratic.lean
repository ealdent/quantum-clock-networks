import TorusStaticWeight

/-! # A quantitative trace bound and two-sided kinetic estimates -/
noncomputable section
namespace ADM.Quantum.Osgood.Static
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler LatticeLift LatticeReduced
open LatticeChart (Complement Mcost scalarEq vectorEq shifted)
open LatticeAtlas (Free)
open TorusModuli (Hom uniform)
open TorusAtlas (Atlas Ball Coord frame frame_free line)
open TorusAtlas.Clip (Window domain domain_iff)
open EinsteinKinetic (MatJet)
open Real (exp)
variable {s c a r : ℝ} {u : Atlas s c} {e : Hom} {x p : Coord}

open TorusLapse (Cap)
open Finset

theorem euclidean (B : Tensor R) (y : Point) :
    ∃ m : ℝ, m^2 = eval y (pair B B) ∧ Cap y B m := by
  have he : eval y (pair B B) = ∑ i, ∑ j, eval y (B i j) ^ 2 := by
    simp only [pair,map_sum,map_mul,sq]
  rw [he]
  have hn : 0 ≤ ∑ i, ∑ j, eval y (B i j)^2 := sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨_,Real.sq_sqrt hn,?_⟩
  intro i j
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs,Real.sq_sqrt hn]
  exact (single_le_sum (f := fun k => eval y (B i k)^2) (fun _ _ => sq_nonneg _)
      (mem_univ j)).trans (single_le_sum (f := fun l => ∑ k, eval y (B l k)^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))

theorem trace_sq (u : Atlas s c) (r : ℝ) (e : Hom) (B : Tensor R) :
    avg ((pair (g (center u e r)).q B)^2) ≤ 324 * avg (pair B B) := by
  rw [← smul_eq_mul,← map_smul]
  apply LatticeGauge.compare
  intro y
  obtain ⟨m,hm,hB⟩ := euclidean B y
  have h := (cap_q u r e y).test hB
  rw [map_smul,smul_eq_mul,map_pow,← hm]
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  linarith only [hh]

theorem raw_upper (u : Atlas s c) (r : ℝ) (e : Hom) (B : Tensor R) :
    avg (kin (g (center u e r)).q B B) ≤ 36 * avg (pair B B) := by
  rw [← smul_eq_mul,← map_smul]
  apply LatticeGauge.compare
  intro y
  have h := TorusStaticKin.both_upper (g (center u e r)).sq B y (row (cap_q u r e y))
  rw [kin,map_sub,map_mul,map_mul,map_smul,smul_eq_mul,show eval y (half R) = 1/2 by rfl]
  linarith only [h,sq_nonneg (eval y (pair (g (center u e r)).q B))]

variable (hd : Ball s u.t (staticState r e))
include hd

theorem upper (B : Tensor R) : avg (kinetic (center u e r) B) ≤ 72 * avg (pair B B) := by
  rw [weighted hd]
  have h := mul_le_mul_of_nonneg_left (raw_upper u r e B) (weight_pos u r e).le
  linarith only [h,mul_le_mul_of_nonneg_right (weight_le u r e) (LatticeGauge.normSq B)]

theorem lower (he : ‖e‖ ≤ 1/768000) (B : Tensor R) (ht : pair (g (center u e r)).q B = 0) :
    avg (pair B B) ≤ 72 * avg (kinetic (center u e r) B) := by
  obtain ⟨hb,_⟩ := TorusStaticCurv.center_geometry hd he
  have h := TorusStaticKin.trace_free_coercive (center u e r) B ht
    (K:=6) (fun y => row (B:=(g (center u e r)).b) (y:=y) (hb y))
  have h' : 0 ≤ avg (kin (g (center u e r)).q B B) := by linarith [LatticeGauge.normSq B]
  rw [weighted hd]
  linarith only [h,mul_le_mul_of_nonneg_right (weight_lower hd he) h']

#print axioms euclidean
#print axioms trace_sq
#print axioms raw_upper
#print axioms upper
#print axioms lower

end ADM.Quantum.Osgood.Static
