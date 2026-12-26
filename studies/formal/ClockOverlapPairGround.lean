import Formal.ClockOverlapPairLaw

/-! Solve, rather than assume, the joint state space. No orientation,
common state of a subject, or relative phase is an input to the
Hamiltonian. The two orientation amplitudes are independent. -/
noncomputable section
namespace ClockNetwork.Overlap.Pair
open Wire Resident
variable {n : ℕ} {i j : Fin n}

def sheet (i j : Fin n) (u : Double (Word n)) (x : Word n) :=
  u (x,lift (quarter i j) x)

theorem on_sheet {u : Double (Word n)} (t : (coupled i j).Fit u) :
    (device n).Fit (sheet i j u) := by
  refine ⟨by simp [device],fun p x => ?_⟩
  change u (compareCell p x,lift (quarter i j) (compareCell p x)) = _
  rw [compatible]
  exact t.2 p (x,lift (quarter i j) x)

theorem reversed {u : Double (Word n)} (t : (coupled i j).Fit u) :
    (coupled i j).Fit (u ∘ Prod.swap) := by
  rw [← Law.kernel,neutral,(Law.kernel _ _).mpr t]
  rfl

theorem lifted (h : 2 ≤ n) (ne : i ≠ j) {f : Word n → ℂ} (k : (device n).Fit f) :
    (coupled i j).Fit (graph f (quarter i j)) := by
  constructor
  · rintro ⟨x,y⟩ bad
    exact if_neg (fun t => bad ((derived h ne x y).mpr (Or.inl t)))
  · rintro p ⟨x,y⟩
    have e : f (compareCell p x) = f x := k.2 p x
    have inj : Function.Injective (compareCell (cross i j p)) :=
      ((device n).twice _).injective
    simp only [coupled,graph,e]
    rw [compatible,inj.eq_iff]

theorem paired (h : 2 ≤ n) (ne : i ≠ j) (u : Double (Word n)) :
    (coupled i j).energy u = 0 ↔
      ∃ f g, (device n).Fit f ∧ (device n).Fit g ∧
        u = graph f (quarter i j) + graph g (quarter i j) ∘ Prod.swap := by
  rw [Law.energy_zero]
  constructor
  · intro k
    refine ⟨_,_,on_sheet k,on_sheet (reversed k),?_⟩
    funext ⟨x,y⟩
    have ne' : ¬ (lift (quarter i j) x = y ∧ lift (quarter i j) y = x) := by
      rintro ⟨a,b⟩
      exact separate ne x (a.trans ((lift _).symm_apply_eq.mpr b.symm).symm)
    simp only [graph,Pi.add_apply,Function.comp_apply,Prod.swap_prod_mk,sheet]
    by_cases a : lift (quarter i j) x = y
    · simp [if_neg (fun b => ne' ⟨a,b⟩),a]
    by_cases b : lift (quarter i j) y = x
    · simp [a,b]
    have p : (coupled i j).cost (x,y) ≠ 0 := by
      change penalty i j (x,y) ≠ 0
      rw [Ne,derived h ne,Equiv.symm_apply_eq]
      exact not_or.mpr ⟨a,Ne.symm b⟩
    simp [a,b,k.1 _ p]
  · rintro ⟨f,g,a,b,rfl⟩
    have t := lifted h ne a
    have v := reversed (lifted h ne b)
    exact ⟨fun z m => by rw [Pi.add_apply,t.1 z m,v.1 z m,add_zero],
      fun p z => by rw [Pi.add_apply,t.2 p z,v.2 p z,Pi.add_apply]⟩

theorem every_bias (h : 2 ≤ n) (ne : i ≠ j) {f : Word n → ℂ} (t : (device n).Fit f)
    (p : ℝ) : (coupled i j).energy (wave i j f p) = 0 := by
  have a := lifted h ne t
  have b := reversed a
  rw [Law.energy_zero]
  constructor
  · intro z k
    have v := b.1 z k
    rw [Function.comp_apply] at v
    simp [wave,superpose,a.1 z k,v]
  · intro q z
    have v := b.2 q z
    simp only [Function.comp_apply] at v
    simp only [wave,superpose,a.2 q z,v]

end ClockNetwork.Overlap.Pair
