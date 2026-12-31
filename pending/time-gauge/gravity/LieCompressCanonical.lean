import LieCompressGuard

/-! # A formal canonical commutation relation with trivial limiting pulses -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open scoped InnerProductSpace Matrix.Norms.L2Operator Topology
open Filter
open ContinuousLinearMap (adjoint adjoint_inner_right adjoint_inner_left)
open NormedSpace (exp)

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {I : Type} [Fintype I] [DecidableEq I] {ι : Type}

def central : Bracket Bool := .comm (.gen false) (.gen true)

private def indicator (w : List Bool) : Mat ℕ :=
  if w = [false,true] then Complex.I • (1 : Mat ℕ) else 0

def area (w : List Bool) : Mat ℕ :=
  (1/2:ℝ) • (indicator w + (indicator w.reverse)ᴴ)

theorem area_real : RealData area := by
  constructor
  · simp [area,indicator]
  intro w
  rw [area,area,List.reverse_reverse,conjTranspose_smul,star_trivial,conjTranspose_add,
    conjTranspose_conjTranspose,add_comm]

def canonical (q : Bracket Bool) := q.expand area

theorem canonical_central : canonical central = Complex.I • (1 : Mat ℕ) := by
  simp only [canonical,central,Bracket.expand,List.cons_append,List.nil_append]
  ext i j
  simp [area,indicator,Matrix.one_apply,Complex.real_smul]
  by_cases h : i = j <;> simp [h]
  ring

theorem canonical_other (q : Bracket Bool) (h : q.degree ≠ 2) : canonical q = 0 := by
  have hz : q.expand (fun _ => (0 : Mat ℕ)) = 0 :=
    q.expand_map (fun _ => (0 : Mat ℕ)) (fun _ _ => (sub_self _).symm) area
  unfold canonical
  refine (q.expand_eq (G:=fun _ => (0 : Mat ℕ)) ?_).trans hz
  intro w hw
  have hn : w ≠ [false,true] := by intro e;apply h;rw [← hw,e];rfl
  have hm : w.reverse ≠ [false,true] := by
    intro e
    apply h
    rw [← hw,← List.length_reverse,e]
    rfl
  simp [area,indicator,hn,hm]

theorem canonical_compatible : Compatible Set.univ canonical :=
  area_real.compatible (fun _ _ => rfl)

/-- Every pulse list, even if its length and strengths change with the cutoff,
has the strong limit identity. Both generators and all degrees above two
vanish on fixed test pairs, but the commutator is exactly i on the diagonal. -/
theorem canonical_sequence (b : HilbertBasis ℕ ℂ X) :
    ∃ R : ℕ → Bool → Op X, Matches b canonical (fun _ _ => 0) R := by
  obtain ⟨R,h⟩ := diagonal b canonical_compatible (fun _ _ => 0) (fun _ _ => isHermitian_zero)
  have he : (fun n => baseline b (fun _ : Bool => (0 : Mat (Fin n)))) =
      (fun _ : ℕ => fun _ : Bool => (0 : Op X)) := by
    funext n i
    ext x
    simp [baseline,place]
  rw [he] at h
  exact ⟨R,h⟩

omit [CompleteSpace X] in
theorem zero_pulses (a : List (ι × ℝ)) : pulses (fun _ => (0 : Op X)) a = 1 := by
  induction a with
  | nil => rfl
  | cons z w ih =>
    rcases z with ⟨i,t⟩
    rw [pulses,evolve,smul_zero,NormedSpace.exp_zero,ih,one_mul]

variable {b : HilbertBasis ℕ ℂ X} {R : ℕ → Bool → Op X}

theorem Matches.trivial (h : Matches b canonical (fun _ _ => 0) R) (x : X)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ a : List (Bool × ℝ), ‖pulses (R n) a x - x‖ < δ := by
  filter_upwards [h.uniform x δ hδ] with n hn a
  simpa only [zero_pulses,ContinuousLinearMap.one_apply] using hn a

theorem Matches.central_entries (h : Matches b canonical (fun _ _ => 0) R) (i j : ℕ) :
    ∀ᶠ n in atTop,
      ⟪b i,(R n false * R n true - R n true * R n false) (b j)⟫_ℂ =
        if i = j then Complex.I else 0 := by
  filter_upwards [h.entries central i j] with n hn
  rw [canonical_central,smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero] at hn
  exact hn

#print axioms central
#print axioms area
#print axioms area_real
#print axioms canonical
#print axioms canonical_central
#print axioms canonical_other
#print axioms canonical_compatible
#print axioms canonical_sequence
#print axioms zero_pulses
#print axioms Matches.trivial
#print axioms Matches.central_entries
end ADM.Quantum.LieCompress
