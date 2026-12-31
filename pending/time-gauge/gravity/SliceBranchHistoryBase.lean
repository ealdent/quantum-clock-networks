import SliceBranchTensorSymbol

/-! # Time-tagged products of physical operators in the specified order -/

noncomputable section
namespace ADM.Slice.Branch.History
open Filter Set
open scoped Topology InnerProductSpace
open Quantum Quantum.Motion
open Quantum.AntiWick.Infinite (neutral)
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (Detector UniformZero packetState clockU atPlanck)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1450000

variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ D : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}

abbrev Query := Detector × ℝ

/-- A bounded time interval, with no restriction on ordering or repeats. -/
def Admissible (S : Set Detector) (D : ℝ) (L : List Query) : Prop :=
  ∀ q ∈ L, q.1 ∈ S ∧ |q.2| ≤ D

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)

/-- Heisenberg pullback of the actual detector at the indicated time. -/
def query (w : Window u a) (h : ℝ) (q : Query) : AntiWick.Infinite.End :=
  compress (clockU (atPlanck β h) ρ w q.2).toLinearIsometry (q.1.dilate (Real.sqrt h)).act

/-- The leftmost listed operator acts last. There is no commutation
assumption and no multiplication of symbols before quantization. -/
def word (w : Window u a) (h : ℝ) (L : List Query) : AntiWick.Infinite.End :=
  (L.map (query β ρ w h)).prod

def value (γ : ℝ → TorusAtlas.State) (q : Query) : ℝ :=
  q.1.value (label β ρ γ q.2)

def classical (γ : ℝ → TorusAtlas.State) (L : List Query) : ℝ :=
  (L.map (value β ρ γ)).prod

theorem word_cons (w : Window u a) (h : ℝ) (q : Query) (L : List Query) :
    word β ρ w h (q :: L) = query β ρ w h q * word β ρ w h L := by
  simp only [word,List.map_cons,List.prod_cons]

theorem classical_cons (γ : ℝ → TorusAtlas.State) (q : Query) (L : List Query) :
    classical β ρ γ (q :: L) = value β ρ γ q * classical β ρ γ L := by
  simp only [classical,List.map_cons,List.prod_cons]

theorem query_apply (w : Window u a) (h : ℝ) (q : Query) (x : ↥neutral) :
    query β ρ w h q x =
      (clockU (atPlanck β h) ρ w q.2).symm
        ((q.1.dilate (Real.sqrt h)).act (clockU (atPlanck β h) ρ w q.2 x)) := by
  let U := clockU (atPlanck β h) ρ w q.2
  change ContinuousLinearMap.adjoint (U : AntiWick.Infinite.End)
    ((q.1.dilate (Real.sqrt h)).act (U x)) = _
  rw [U.adjoint_eq_symm]
  rfl

theorem query_bound (w : Window u a) (h : ℝ) (q : Query) (x : ↥neutral) :
    ‖query β ρ w h q x‖ ≤ q.1.cap * ‖x‖ := by
  let F := q.1.dilate (Real.sqrt h)
  have ha : ‖F.act‖ ≤ q.1.cap :=
    AntiWick.Infinite.physical_norm _ _ F.bounded F.invariant
  rw [query_apply,LinearIsometryEquiv.norm_map]
  refine (F.act.le_of_opNorm_le ha _).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map]

theorem query_error (w : Window u a) (h : ℝ) (q : Query) (x : ↥neutral) (r : ℝ) :
    ‖query β ρ w h q x - (r:ℂ) • x‖ =
      ‖(q.1.dilate (Real.sqrt h)).act (clockU (atPlanck β h) ρ w q.2 x) -
        (r:ℂ) • clockU (atPlanck β h) ρ w q.2 x‖ := by
  rw [query_apply,← (clockU (atPlanck β h) ρ w q.2).norm_map
    ((clockU (atPlanck β h) ρ w q.2).symm _ - _), map_sub,map_smul,
    LinearIsometryEquiv.apply_symm_apply]

theorem bound {S : Set Detector} (hS : S.Finite) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ B ∈ S, B.cap ≤ C := by
  obtain ⟨C,hC⟩ := (hS.image (fun B => B.cap)).bddAbove
  exact ⟨max 1 C,le_max_left _ _,fun B hB =>
    (hC (mem_image_of_mem _ hB)).trans (le_max_right _ _)⟩

theorem classical_bound {S : Set Detector} {C : ℝ} (hc : 1 ≤ C)
    (hC : ∀ B ∈ S, B.cap ≤ C) (γ : ℝ → TorusAtlas.State)
    {N : ℕ} {L : List Query} (hn : L.length ≤ N) (ha : Admissible S D L) :
    |classical β ρ γ L| ≤ C^N := by
  induction L generalizing N with
  | nil => simpa [classical] using one_le_pow₀ hc (n:=N)
  | cons q L ih =>
    cases N with
    | zero => simp at hn
    | succ N =>
      rw [classical_cons,abs_mul,pow_succ']
      apply mul_le_mul ((q.1.bounded _).trans (hC _ (ha q (by simp)).1)) _
        (abs_nonneg _) (zero_le_one.trans hc)
      exact ih (by simpa using hn) (fun r hr => ha r (List.mem_cons_of_mem _ hr))

#print axioms query_error
#print axioms classical_bound
end ADM.Slice.Branch.History
