import GowdyPairCommute

/-! # Residual symmetry forces equal canonical transfer on the pair

It is enough to commute with the quarter turn. This distinguishes
different real transfer matrices even if their squeezing magnitudes agree.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000

open Real UV

theorem coherent_injective : Function.Injective coherent := by
  intro z w he
  have hn : ‖coherent w‖ = 1 := by
    rw [← W₂_vacuum,LinearIsometryEquiv.norm_map,vacuum₂_norm]
  have ht : ‖⟪coherent z,coherent w⟫_ℂ‖ = 1 := by
    rw [he,inner_self_eq_norm_sq_to_K,hn]
    simp
  rw [coherent_gram,norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),Real.exp_eq_one_iff] at ht
  have h0 : Label.distanceSq z w = 0 := by linarith
  have hz (a b c d : ℝ) (h : a^2+b^2+(c^2+d^2) = 0) :
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    have hs := sq_nonneg a
    have ht := sq_nonneg b
    have hu := sq_nonneg c
    have hv := sq_nonneg d
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith
  obtain ⟨hq,hp,hr,hs⟩ := hz (w.q-z.q) (w.p-z.p) (w.r-z.r) (w.s-z.s) h0
  obtain ⟨q,p,r,s⟩ := z
  obtain ⟨a,b,c,d⟩ := w
  simp only [sub_eq_zero] at hq hp hr hs
  rw [hq,hp,hr,hs]

def Label.separate (M N : Step) (z : Label) : Label :=
  ⟨M.top z.q z.p,M.bot z.q z.p,N.top z.r z.s,N.bot z.r z.s⟩

theorem pair_separate (M N : Step) (A B : Unitary) (ha : Implements M A)
    (hb : Implements N B) (z : Label) (f : H₂) :
    pair A B (W₂ z f) = W₂ (Label.separate M N z) (pair A B f) := by
  refine ket₂_total.ext (A := (W₂ z).trans (pair A B))
    (B := (pair A B).trans (W₂ (Label.separate M N z))) ?_ f
  rintro ⟨x,y⟩
  simp only [LinearIsometryEquiv.trans_apply,W₂,pair_ket₂,ha _ _ _,hb _ _ _,Label.separate]

theorem quarter_rigidity (M N : Step) (A B : Unitary)
    (ha : Implements M A) (hb : Implements N B)
    (hc : ∀ f, R (π/2) (pair A B f) = pair A B (R (π/2) f)) : M = N := by
  have hr (z : Label) : Label.rot (π/2) (Label.separate M N z) =
      Label.separate M N (Label.rot (π/2) z) := by
    let f := (pair A B).symm ((R (π/2)).symm vacuum₂)
    have he := hc (W₂ z f)
    rw [pair_separate M N A B ha hb,R_W₂,R_W₂,pair_separate M N A B ha hb,← hc f] at he
    have hy : R (π/2) (pair A B f) = vacuum₂ := by simp only [f,LinearIsometryEquiv.apply_symm_apply]
    rw [hy,W₂_vacuum,W₂_vacuum] at he
    exact coherent_injective he
  have he (q p : ℝ) : N.top q p = M.top q p ∧ N.bot q p = M.bot q p := by
    have h := hr ⟨0,0,q,p⟩
    constructor
    · simpa [Label.rot,Label.separate] using congrArg Label.q h
    · simpa [Label.rot,Label.separate] using congrArg Label.p h
  have h1 := he 1 0
  have h2 := he 0 1
  obtain ⟨a,b,c,d⟩ := M
  obtain ⟨a',b',c',d'⟩ := N
  simp only [Step.top,Step.bot,mul_zero,mul_one,zero_add,add_zero] at h1 h2
  rw [h1.1,h1.2,h2.1,h2.2]

theorem R_commute_iff (M N : Step) (hm : M.det = 1) (A B : Unitary)
    (ha : Implements M A) (hb : Implements N B) :
    (∀ θ f, R θ (pair A B f) = pair A B (R θ f)) ↔ M = N := by
  constructor
  · exact fun hc => quarter_rigidity M N A B ha hb (hc (π/2))
  · rintro rfl
    exact fun θ => R_commute_implements θ M hm A B ha hb

#print axioms coherent_injective
#print axioms quarter_rigidity
#print axioms R_commute_iff
end ADM.Gowdy.Weyl
