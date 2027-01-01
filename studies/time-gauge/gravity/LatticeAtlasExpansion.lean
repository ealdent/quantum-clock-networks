import LatticeAtlasFields

/-! # Exact Fourier interpretation of the chart data

Both assertions use unconditional sums, so no prescribed ordering of
sites or angular cutoff enters the reconstruction. -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open TensorForm (Index K vector amplitude)
open LatticeTT (pol)
variable {s c t : ℝ} {d : State}

structure Expansion (x : Data) (A : Tensor R) : Prop where
  point : ∀ a b y, HasSum (fun i => eval y (x i • atomTT i a b)) (eval y (A a b))
  weak : ∀ B : Tensor R, HasSum (fun i => x i * pairing (packT B) (TensorForm.vector i))
    (pairing (packT B) (packT A))

theorem expanding {L : Index → State →L[ℝ] ℝ} (hL : ∀ i, ‖L i‖ ≤ 1)
    {F : Mat State} (h : Represents (beam L) F) (w : State)
    {x : Data} (hx : ∀ i, t * (envelope i * Real.sin (L i w)) = x i) :
    Expansion x (t • F w) := by
  constructor
  · intro a b y
    have e := (h a b w y).mul_left t
    simp only [beam,Pi.smul_apply,map_smul,smul_eq_mul,← mul_assoc,hx] at e ⊢
    exact e
  · intro B
    have e : HasSum (fun i => avg (pair B (beam L i w))) (avg (pair B (F w))) := by
      simp only [pair,map_sum]
      exact sum_three fun a => sum_three fun b =>
        sum_mean (a := fun i => beam L i w a b) (b := F w a b)
          (h a b w) budget_sum (fun i y => ((beam_budget L hL).cost i a b).eval w y) _
    have l := e.mul_left t
    simp only [← field_pair,beam,map_smul,atom_pack,smul_eq_mul,← mul_assoc,hx] at l
    simpa only [map_smul,smul_eq_mul] using l

variable {x p : Data} {A B : Tensor R}

theorem Expansion.read (h : Expansion x A) (i : Index) :
    pairing (TensorForm.vector i) (packT A) = x i := by
  have e := h.weak (atomTT i)
  rw [atom_pack] at e
  have r : HasSum (fun j => x j * pairing (TensorForm.vector i) (vector j)) (x i) := by
    convert hasSum_single (f:=fun j => x j * pairing (TensorForm.vector i) (vector j)) i
      (fun j hj => by simp only [TensorForm.basis.2 (Ne.symm hj),mul_zero]) using 1
    rw [TensorForm.basis.1 i,mul_one]
  exact e.unique r

theorem Expansion.inner (h : Expansion x A) (k : Expansion p B) :
    HasSum (fun i => x i * p i) (avg (pair B A)) := by
  rw [← field_pair]
  exact (h.weak B).congr_fun fun i => by rw [HJ.Sample.pair_symm (packT B),k.read i]

theorem Expansion.unique (h : Expansion x A) (k : Expansion x B) : A = B := by
  funext a b
  exact eval_ext fun y => (h.point a b y).unique (k.point a b y)

variable (u : Atlas s c)

theorem Atlas.expansionX (h : Ball s u.t d) : Expansion (coefficient d.2.1) (u.X d) :=
  expanding position_le u.hsum _ h.position

theorem Atlas.expansionK (h : Ball s u.t d) : Expansion (coefficient d.2.2) (u.K d) :=
  expanding impulse_le u.ksum _ h.impulse

theorem Atlas.readX (h : Ball s u.t d) (i : Index) :
    pairing (TensorForm.vector i) (packT (u.X d)) = envelope i * d.2.1 i :=
  (u.expansionX h).read i

theorem Atlas.readP (h : Ball s u.t d) (i : Index) :
    pairing (TensorForm.vector i) (packT (u.P d)) = Real.exp (-(2*d.1)) * coefficient d.2.2 i := by
  have e := atom_free i
  have z : pairing (TensorForm.vector i) (packT (u.Z d)) = 0 := by
    rw [← atom_pack,field_pair]
    exact (u.complement d).cut _ e.sym e.trace e.div
  rw [Atlas.P,map_add,map_add,map_smul,map_smul,z,add_zero,(u.expansionK h).read i,smul_eq_mul]

#print axioms Atlas.readX
#print axioms Atlas.readP
#print axioms Expansion.inner
end ADM.Quantum.LatticeAtlas
