import LatticeAtlasMetric

/-! # Superposition with a summable joint Fourier budget -/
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

variable {ι : Type} {b : ι → ℝ} {a : ι → Family E} {f : Family E}

def Expands (a : ι → Family E) (f : Family E) : Prop :=
  ∀ s x, HasSum (fun i => eval x (a i s)) (eval x (f s))

theorem Expands.d (h : Expands a f) (hb : Summable b)
    (ha : ∀ i, Cost (a i) (b i)) (j : I) :
    Expands (fun i s => chart.d j (a i s)) (fun s => chart.d j (f s)) := by
  intro s x
  have bd (i : ι) (y : Point) : ‖eval y (chart.d j (a i s))‖ ≤ b i := by
    obtain ⟨κ,u,hf,hu,he⟩ := ha i
    exact ((hf.d hu s y j).norm_le_of_bounded hu.hasSum
      (fun k => (u k).d_le s y j)).trans he
  have d := hasDerivAt_tsum hb (fun i => hasDerivAt_axis j (a i s) x)
    (fun i y => bd i (x + y • axis j)) (y₀ := 0) (h s _).summable 0
  have e (y : ℝ) := (h s (x + y • axis j)).tsum_eq
  simp_rw [e] at d
  have r := d.unique (hasDerivAt_axis j (f s) x 0)
  simp only [zero_smul,add_zero] at r
  rw [← r]
  exact (hb.of_norm_bounded (fun i => bd i x)).hasSum

theorem Expands.budget (h : Expands a f) (hb : Summable b)
    (ha : ∀ i, Cost (a i) (b i)) : Cost f (∑' i, b i) := by
  obtain ⟨g,hg,he⟩ := cost_sum ha hb.hasSum
  have e : f = g := funext fun s => eval_ext fun x => (h s x).unique (he s x)
  exact e.symm ▸ hg

structure FamilyBudget (U : ι → Mat E) (b : ι → ℝ) : Prop where
  sum : Summable b
  tt : ∀ n s, Free (U n s)
  cost : ∀ n i j, Cost (fun s => U n s i j) (b n)
  first : ∀ n l i j, Cost (fun s => chart.d l (U n s i j)) (b n)
  second : ∀ n l k i j, Cost (fun s => chart.d k (chart.d l (U n s i j))) (b n)

def Represents (U : ι → Mat E) (X : Mat E) : Prop :=
  ∀ i j, Expands (fun n s => U n s i j) (fun s => X s i j)

variable {U : ι → Mat E} {X : Mat E}

theorem Represents.free (e : Represents U X) (h : FamilyBudget U b) (s : E) :
    Free (X s) := by
  constructor
  · intro i j
    apply eval_ext
    intro x
    have t := e i j s x
    simp_rw [show ∀ n, U n s i j = U n s j i from fun n => (h.tt n s).sym i j] at t
    exact t.unique (e j i s x)
  · apply eval_ext
    intro x
    have t : HasSum (fun n => eval x (pair delta (U n s))) (eval x (pair delta (X s))) := by
      simp only [pair_delta,diag,map_sum]
      exact sum_three fun i => e i i s x
    simp_rw [show ∀ n, pair delta (U n s) = 0 from fun n => (h.tt n s).trace,map_zero] at t
    rw [map_zero]
    exact t.unique hasSum_zero
  · funext j
    apply eval_ext
    intro x
    have t : HasSum (fun n => eval x (divT chart (U n s) j)) (eval x (divT chart (X s) j)) := by
      simp only [divT,map_sum]
      exact sum_three fun i => (e i j).d h.sum (fun n => h.cost n i j) i s x
    simp_rw [show ∀ n, divT chart (U n s) = 0 from fun n => (h.tt n s).div,
      Pi.zero_apply,map_zero] at t
    rw [Pi.zero_apply,map_zero]
    exact t.unique hasSum_zero

theorem Represents.profile (e : Represents U X) (h : FamilyBudget U b) : Profile X := by
  have ed (l i j : I) := (e i j).d h.sum (fun n => h.cost n i j) l
  exact ⟨e.free h,
    fun i j => ⟨_,(e i j).budget h.sum fun n => h.cost n i j⟩,
    fun l i j => ⟨_,(ed l i j).budget h.sum fun n => h.first n l i j⟩,
    fun l k i j => ⟨_,((ed l i j).d h.sum (fun n => h.first n l i j) k).budget
      h.sum fun n => h.second n l k i j⟩⟩

theorem FamilyBudget.realize (h : FamilyBudget U b) :
    ∃ X, Represents U X ∧ Profile X := by
  choose a _ ha using fun i j => cost_sum (fun n => h.cost n i j) h.sum.hasSum
  let X := fun s i j => a i j s
  have e : Represents U X := fun i j => ha i j
  exact ⟨X,e,e.profile h⟩

#print axioms FamilyBudget.realize
end ADM.Quantum.LatticeAtlas
