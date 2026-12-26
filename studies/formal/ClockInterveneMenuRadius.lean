import Formal.ClockInterveneMenuUniform

/-! Exact deterministic noise threshold for a given target. Two agreement rates suffice whenever even the complete table could separate the two hypotheses under independent per-cell errors. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D] (L : Laws A B C D)
variable [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
variable {ρ : Table (A × B)} {τ : Table (C × D)}

def width (ρ : Table (A × B)) (τ : Table (C × D)) : ℝ :=
  univ.sup' univ_nonempty fun p =>
    |rates L (arrange (tensor ρ τ)) p - rates L (baseline L ρ τ) p|

theorem greatest (ρ : Table (A × B)) (τ : Table (C × D)) :
    ∃ p : Settings L, width L ρ τ =
    |rates L (arrange (tensor ρ τ)) p - rates L (baseline L ρ τ) p| := by
  obtain ⟨p,_,e⟩ := exists_mem_eq_sup' (univ_nonempty (α := Settings L)) (fun p =>
    |rates L (arrange (tensor ρ τ)) p - rates L (baseline L ρ τ) p|)
  exact ⟨p,e⟩

theorem cell (ρ : Table (A × B)) (τ : Table (C × D)) (p : Settings L) :
    |rates L (arrange (tensor ρ τ)) p - rates L (baseline L ρ τ) p| ≤ width L ρ τ :=
  le_sup' (fun v => |rates L (arrange (tensor ρ τ)) v - rates L (baseline L ρ τ) v|)
    (mem_univ p)

def nearPair (p : Settings L) (u v : Settings L → ℝ) (ε : ℝ) : Prop :=
  |u p - v p| ≤ ε ∧ |u (flip p) - v (flip p)| ≤ ε

theorem preselect (r : State ρ) (s : State τ) :
    ∃ p : Settings L, ∀ (ε : ℝ), 2*ε < width L ρ τ → ∀ u : Settings L → ℝ,
      (nearPair L p u (rates L (arrange (tensor ρ τ))) ε →
        width L ρ τ / 2 < |residual (clockPart L) u p|) ∧
      ∀ S, State S → quiet L S → nearPair L p u (rates L S) ε →
        |residual (clockPart L) u p| < width L ρ τ / 2 := by
  obtain ⟨p,e⟩ := greatest L ρ τ
  rw [← contrast_value L r s] at e
  refine ⟨p,fun ε k u => ⟨?_,?_⟩⟩
  · intro h
    have t := (stable_pair (clockPart L) u _ p).trans (max_le h.1 h.2)
    have d := (abs_abs_sub_abs_le_abs_sub _ _).trans t
    linarith only [e,k,(abs_le.mp d).1]
  intro S a b h
  have t := (stable_pair (clockPart L) u _ p).trans (max_le h.1 h.2)
  have z : residual (clockPart L) (rates L S) p = 0 := constant_on (clockPart L) a b p
  rw [z,sub_zero] at t
  linarith

theorem overlap (r : State ρ) (s : State τ) (ε : ℝ) :
    (∃ S, State S ∧ separateInputs S ∧ Invariant (sumLaw L.firstSite L.secondSite) S ∧
      ∃ u : Settings L → ℝ, ∀ p,
        |u p - rates L (arrange (tensor ρ τ)) p| ≤ ε ∧ |u p - rates L S p| ≤ ε) ↔
    width L ρ τ ≤ 2*ε := by
  constructor
  · rintro ⟨S,a,b,c,u,t⟩
    by_contra! n
    obtain ⟨p,m⟩ := preselect L r s
    have h := m ε n u
    exact (h.1 ⟨(t p).1,(t _).1⟩).not_ge
      (h.2 _ a (product_quiet L b c) ⟨(t p).2,(t _).2⟩).le
  intro h
  obtain ⟨a,b,c⟩ := admitted L r s
  refine ⟨_,a,b,c,fun p => (rates L (arrange (tensor ρ τ)) p + rates L (baseline L ρ τ) p)/2,?_⟩
  intro p
  obtain ⟨x,y⟩ := abs_le.mp ((cell L ρ τ p).trans h)
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem width_pos (r : State ρ) (s : State τ) : 0 < width L ρ τ ↔ L.active ρ τ := by
  have h : width L ρ τ ≤ 0 ↔
      fits separateInputs L.firstSite L.secondSite (arrange (tensor ρ τ)) := by
    constructor
    · intro u
      obtain ⟨t,i,z⟩ := admitted L r s
      refine ⟨_,t,i,z,(finite (arrange_state (tensor_state r s)) t).mpr ?_⟩
      intro p q
      exact sub_eq_zero.mp (abs_nonpos_iff.mp ((cell L ρ τ (p,q)).trans u))
    rintro ⟨S,t,i,z,v⟩
    obtain ⟨p,d⟩ := greatest L ρ τ
    rw [d]
    have e := necessary v
    unfold sameRates at e
    exact (two_cells L r s t (product_quiet L i z) p).trans
      (max_le (by simp [rates,table,e]) (by simp [rates,table,e]))
  rw [← not_le,h,separated L r s,not_not]

end Menu

end ClockNetwork.Intervene.Visibility
