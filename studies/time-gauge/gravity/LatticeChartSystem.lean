import LatticeChartCurvature
import LatticeChartTransport

/-! # The projected nonlinear equations and their exact first differences -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeCharge (Site Data charge synth idx)

theorem geometry : Geometry where
  removedCut := cut_removed
  unique := fun _ _ _ => cut_unique
  scalar := fun _ _ _ => scalar_shift
  vector := fun _ _ _ => vector_shift

def linked (z : E → Q) (d : E → ℝ) (B : Mat E) : Relation E :=
  fun s t u => (g (z t)).q = shifted u (g (z s)).q ∧ d t = d s ∧ B t = shifted u (B s)

def system (z : E → Q) (d : E → ℝ) (B X : Mat E) : RHS E :=
  (fun s => scalarEq (z s) (d s) (B s + X s),
    fun j s => vectorEq (z s) (B s + X s) j)

section
omit [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem system_moves {z : E → Q} {d : E → ℝ} {B X : Mat E}
    (hx : Equivariant (linked z d B) X) :
    Moves (linked z d B) (system z d B X) := by
  constructor
  · intro s t u h
    simp only [system,hx h,h.2.1,h.2.2,← shifted_add,scalar_shift h.1]
  · intro s t u h j
    simp only [system,hx h,h.2.2,← shifted_add,vector_shift h.1]

theorem system_centered (z : E → Q) (d : E → ℝ) (B X : Mat E) (j : I) (s : E) :
    avg ((system z d B X).2 j s) = 0 := by
  simp only [system,vectorEq,center,map_smul,map_sub,avg_one,smul_eq_mul,mul_one,sub_self,mul_zero]

theorem source_centered (z : E → Q) (d : E → ℝ) (B X Y : Mat E) (j : I) (s : E) :
    avg ((system z d B (X+Y) - system z d B X - linear Y).2 j s) = 0 := by
  simp only [Prod.snd_sub,Pi.sub_apply,map_sub,system_centered,sub_self]
  rw [show (linear Y).2 j s = divT chart (Y s) j from rfl,div_mean,sub_zero]

end

theorem scalar_step {z : Q} {A : Tensor R} (h : (g z).q = delta + A)
    (d : ℝ) (B X Y : Tensor R) :
    scalarEq z d (B+(X+Y)) - scalarEq z d (B+X) - pair delta Y =
      pair A Y - d • ((g z).w *
        (kin (g z).q (B+X) Y + kin (g z).q Y (B+X) + kin (g z).q Y Y)) := by
  have hp : pair (g z).q Y = pair delta Y + pair A Y := by rw [h,add_pair]
  rw [← add_assoc B]
  simp only [scalarEq,kin_add_left,kin_add_right,pair_add,hp,mul_add,smul_sub,smul_add]
  abel

theorem center_add (a b : R) : center (a+b) = center a + center b := by
  simp only [center,map_add,add_smul]
  abel

theorem vector_base {z : Q} {A B : Tensor R} (h : (g z).q = delta + A) (hb : Transverse B)
    (i : I) : vectorEq z (B+0) i = (-(1/2) : ℝ) • center (flux A B i) := by
  rw [vectorEq,h,add_zero,flux_left,flux_flat hb.sym,hb.div,Pi.zero_apply,add_zero,neg_zero,
    zero_add]

theorem vector_step {z : Q} {A : Tensor R} (h : (g z).q = delta + A)
    (B X : Tensor R) {Y : Tensor R} (hy : Sym Y) (i : I) :
    vectorEq z (B+(X+Y)) i - vectorEq z (B+X) i - divT chart Y i =
      (-(1/2) : ℝ) • center (flux A Y i) := by
  have e : center (flux delta Y i) = (-2:ℝ) • divT chart Y i := by
    rw [center,flux_flat hy,map_neg,map_add,div_mean,add_zero,neg_zero,zero_smul,sub_zero,
      neg_smul,two_smul]
  rw [← add_assoc B,vectorEq,vectorEq,flux_right,center_add,smul_add,add_sub_cancel_left,
    h,flux_left,center_add,e,smul_add,smul_smul,show (-(1/2):ℝ)*(-2) = 1 by norm_num,one_smul]
  abel

#print axioms geometry
#print axioms system_moves
#print axioms scalar_step
#print axioms vector_step
end ADM.Quantum.LatticeChart
