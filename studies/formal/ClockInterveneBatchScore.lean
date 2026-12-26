import Formal.ClockInterveneBank

/-! A near-certain pass against near-certain rejection. The target supplies independent copies, while one stationary explanation can coordinate every output across the entire batch. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
abbrev Schedule (J : Laws A B C D) := Bank J.firstSite J.secondSite
variable {m : ℕ}
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable (J : Laws A B C D) {ρ : Table (A × B)} {τ : Table (C × D)}

def roundLaw (ρ : Table (A × B)) (τ : Table (C × D)) (t : ℝ) (T : Schedule J)
    (q : Question m) := answers T (readout J ρ τ t q)

def predicted (ρ : Table (A × B)) (τ : Table (C × D)) (t : ℝ) (T : Schedule J)
    (m n : ℕ) := sequenceLaw n (roundLaw (m := m) J ρ τ t T)

theorem prediction_ok (s : State ρ) (u : State τ) (t : ℝ) (T : Schedule J) (n : ℕ)
    (q : Question m) : Prob (predicted J ρ τ t T m n q) :=
  valid_copies (answers_ok T (normalized J s u t q)) n

theorem resolves (s : State ρ) (u : State τ) {x y : Lab A B C D}
    (w : J.transition ρ τ x y) :
    ∃ T : Schedule J, ∀ m : ℕ,
      separated (difference (m := m)) (roundLaw J ρ τ (step m (gap J x y)) T) := by
  have d : x ≠ y := fun e => w.2.1 (by rw [e])
  obtain ⟨T,f⟩ := fixed_tests d w.1.1 w.1.2
  refine ⟨T,?_⟩
  intro m q r a b e
  exact different J w b.symm a.symm
    (f (normalized J s u _ _) (normalized J s u _ _) e)

/-- A single schedule works for every number of questions, recalibrating
only the size of each phase increment. The two settings stay unchanged
over the entire batch. -/
theorem exponential (s : State ρ) (u : State τ) (w : J.active ρ τ) :
    ∃ (T : Schedule J) (Δ : ℝ), Δ ≠ 0 ∧
      ∀ m : ℕ, 0 < m → ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ n : ℕ, 0 < n →
      let model := predicted J ρ τ (step m Δ) T m n
      1 - ((m-1 : ℕ) : ℝ)*r^n ≤ score difference model model := by
  obtain ⟨x,y,g⟩ := w
  obtain ⟨T,f⟩ := resolves J s u g
  refine ⟨T,gap J x y,sub_ne_zero.mpr g.2.1,?_⟩
  intro m k
  letI : NeZero m := ⟨k.ne'⟩
  have h (q : Question m) := answers_ok T (normalized J s u (step m (gap J x y)) q)
  obtain ⟨r,a,b,z⟩ := uniform (p := roundLaw J ρ τ _ T) h (f m)
  exact ⟨r,a,b,fun n l => reliability h a z rival_count n l⟩

/-- The alternative can use arbitrary finite systems and a common response
to the entire rotated handoff. It need not repeat the preparation, the
readers, or a product probability law. -/
theorem decisive (s : State ρ) (u : State τ) (w : J.active ρ τ) {ε : ℝ} (e : 0 < ε) :
    ∃ (m n : ℕ) (t : ℝ) (T : Schedule J), 1 < m ∧ 0 < n ∧
      let model := predicted J ρ τ t T m n
      (∀ q, Prob (model q)) ∧ 1 - ε < score difference model model ∧
      ∀ {X : Type} [Fintype X] (H K : X → ℝ) (r : Table X),
        Invariant (fun x => H x + K x) r →
        ∀ (f : Table X → (Fin n → Sheet) → ℝ),
        (∀ q : Question m, Prob (f (drive H K t q r))) →
        score difference model (fun q => f (drive H K t q r)) < ε := by
  obtain ⟨T,Δ,_,v⟩ := exponential J s u w
  obtain ⟨m,h,c⟩ := limit ε e
  obtain ⟨r,a,b,l⟩ := v m (by omega)
  obtain ⟨n,k,y⟩ := repeat_enough a b e (m-1)
  refine ⟨m,n,step m Δ,T,h,k,prediction_ok J s u _ T n,?_,?_⟩
  · exact lt_of_lt_of_le (sub_lt_sub_left y 1) (l n k)
  intro X _ H K x g f p
  exact lt_of_le_of_lt (stationary_cap _ _ _ _ g f p) c
end Decision

end ClockNetwork.Intervene.Visibility
