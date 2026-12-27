import Frontiers.time_gauge.extensions.MixedClock

/-! A single exact constrained field witnessing all three error statements.
Any candidate with two independently prepared mixed copies incurs a
penalty above the optimum shared lottery. -/
namespace SizeTest
open Filter Topology SizeRead SizeIVP Modes
noncomputable section

def dataCost (f : ℝ → Triple) (y : Test → ℝ → ℝ) (δ : ℝ) :=
  ∀ E, Allowed E → late (fun s => prob E (f s)) (y E) δ

theorem separation {ι : Type*} [Fintype ι] [DecidableEq ι] (count : 2 ≤ Fintype.card ι)
    {m k q : ℝ} (hm : 0 < m) (hk : 0 < k) (lo : 0 ≤ q) (hi : q ≤ 1/3) :
    ∃ (x : Fin 3 → States ι) (Ψ Ψ' : ℝ → States ι),
      levelsAt m x ∧ orthogonal x ∧ fieldEq k q m Ψ Ψ' ∧ make x (sample x Ψ) = Ψ ∧
      let f := sample x Ψ
      ¬ fits f ∧
      (∀ δ, dataCost f (fun E _ => expect E (middle balanced)) δ ↔ Real.sqrt 2/8 ≤ δ) ∧
      (∀ y, fits y → (∀ i, Tendsto (fun s => pop (y s) i) atTop (𝓝 (pop balanced i))) →
        ∀ δ, dataCost f (fun E s => prob E (y s)) δ ↔ Real.sqrt 2/4 ≤ δ) ∧
      ∀ ρ, (∀ᶠ s in atTop, density (ρ s)) → mixedFit ρ →
        ∃ p, ∀ δ, late (fun s => prob (witness p) (f s))
          (fun s => expect (witness p) (iid (ρ s))) δ → (Real.sqrt 2 + 1)/8 ≤ δ := by
  obtain ⟨x,Ψ,Ψ',u,a,b,c,d,n,g,r,_,bad⟩ := attain count hm hk lo hi
  have o := winding hk (by positivity : 0 < 2*m) hi (n 0) g
  rw [r] at o
  obtain ⟨z,w⟩ := numbers
  refine ⟨x,Ψ,Ψ',a,b,c,d,bad,?_,?_,?_⟩
  · intro δ
    rw [← z,← (all_shared o (fun _ => 0) (δ:=δ)).2.2]
    unfold dataCost
    apply forall_congr'
    intro E
    apply forall_congr'
    intro h
    simp only [middle_value h,shared h]
  · intro y good p δ
    unfold dataCost
    rw [one_model o good p,z]
    ring_nf
  · intro ρ good p
    obtain ⟨i,h⟩ := independent o good p
    refine ⟨i,fun δ v => ?_⟩
    have t := h δ v
    rw [z,w] at t
    linarith

end
end SizeTest
