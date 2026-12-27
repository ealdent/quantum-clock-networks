import Formal.ClockOverlapModes

/-! Both possibilities have one minimum-energy ray. They give identical
probabilities on the raw records and opposite detector signs. -/
noncomputable section
namespace ClockNetwork.Overlap
open Finset Resident
variable {V : Type} {e : V ≃ V} {s g : V → Bool}

def split (g : V → Bool) (c : ℂ) : Wave V := fun x => sign (x.2 ^^ g x.1) * c
def plain (c : ℂ) : Wave V := fun _ => c

theorem same_words (g : V → Bool) (c : ℂ) (x : V × Bool) :
    Complex.normSq (split g c x) = Complex.normSq (plain c x) := by
  simp [split,plain]

theorem silent (g : V → Bool) (c : ℂ) : plus (split g c) = 0 := by
  funext x
  obtain ⟨v,b⟩ := x
  cases b <;> cases k : g v <;> simp [plus,split,exchange,k]

theorem loud (c : ℂ) : plus (plain c : Wave V) = plain c := by
  funext x
  simp only [plus,plain]
  ring

theorem split_ok (k : Fits e s g) (c : ℂ) : Agrees e s (split g c) := by
  intro x
  simp only [split,strand k]

theorem eigen {f : Wave V} (k : Agrees e s f) (μ : ℝ) (x : V × Bool) :
    H e s μ f x = μ * plus f x := by
  have u := k ((join e s).symm x)
  rw [Equiv.apply_symm_apply] at u
  rw [H,k x,← u]
  ring

theorem flat_mode (k : Fits e s g) (μ : ℝ) (c : ℂ) : H e s μ (split g c) = 0 := by
  funext x
  rw [eigen (split_ok k _),silent,Pi.zero_apply,mul_zero]

theorem common_mode (e : V ≃ V) (s : V → Bool) (μ : ℝ) (c : ℂ) (x : V × Bool) :
    H e s μ (plain c) x = μ * plain c x := by simp [H,loud,plain]

theorem delta_eq (e : V ≃ V) (s : V → Bool) (f : Wave V) :
    delta e s f = 0 ↔ Agrees e s f := by
  simp only [delta,funext_iff,Pi.zero_apply,sub_eq_zero,Agrees]
  exact forall_congr' fun _ => eq_comm

variable [Fintype V] [Nonempty V]

omit [Nonempty V] in
theorem earned (e : V ≃ V) (s : V → Bool) (μ : ℝ) (c : ℂ) :
    energy e s μ (plain c) = μ * Law.mass (plain c : Wave V) := by
  rw [budget,loud,(delta_eq _ _ _).mpr (fun _ => rfl), (Law.zero_mass _).mpr rfl,zero_add]

variable (h : Single e) {μ κ : ℝ}
include h

theorem flat (k : Fits e s g) (hp : 0 < μ) (f : Wave V) :
    energy e s μ f = 0 ↔ ∃ c, f = split g c := by
  rw [budget,add_eq_zero_iff_of_nonneg (Law.positive_mass _)
    (mul_nonneg hp.le (Law.positive_mass _)),Law.zero_mass,delta_eq,mul_eq_zero]
  simp only [hp.ne',false_or,Law.zero_mass]
  constructor
  · rintro ⟨u,d⟩
    obtain ⟨a⟩ := ‹Nonempty V›
    obtain ⟨name,t⟩ := (all_names h f k a).mp u
    have r := congrFun d (a,false)
    simp only [plus,Pi.zero_apply,div_eq_zero_iff,OfNat.ofNat_ne_zero,or_false,
      exchange,Equiv.coe_fn_mk,t] at r
    have eq : name true = -name false := by
      cases z : g a <;> simp [z,add_comm,eq_neg_iff_add_eq_zero] at r ⊢
      all_goals exact r
    refine ⟨name false,?_⟩
    funext x
    rw [t,split]
    cases x.2 ^^ g x.1 <;> simp [eq]
  · rintro ⟨c,rfl⟩
    exact ⟨split_ok k _,silent _ _⟩

theorem twisted (odd : loop s = -1) (k : Gap e s κ) (small : μ < κ) (f : Wave V) :
    energy e s μ f = μ * Law.mass f ↔ ∃ c, f = plain c := by
  constructor
  · intro opt
    have b := price e s k μ f
    rw [opt] at b
    have z : Law.mass (minus f) = 0 := by
      by_contra ne
      have := mul_pos (sub_pos.mpr small) (lt_of_le_of_ne (Law.positive_mass _) (Ne.symm ne))
      linarith
    rw [budget,exhaustive f,z,add_zero] at opt
    have eq := (delta_eq e s f).mp ((Law.zero_mass _).mp (by linarith only [opt]))
    obtain ⟨a⟩ := ‹Nonempty V›
    exact ⟨f (a,false),funext fun x => no_names h odd f eq x _⟩
  · rintro ⟨c,rfl⟩
    exact earned _ _ _ _

end ClockNetwork.Overlap
