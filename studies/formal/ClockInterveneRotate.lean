import Formal.ClockInterveneCoupler

/-! Explicit couplers, including locality of the entire linear operator. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Complex Finset
open scoped ComplexConjugate

variable {i j : Site}

theorem pair_square (ne : i ≠ j) {a b c : ℝ} (s : a+b=1) (p : c^2=a*b) (f : Vector) :
    mixPair i j a b c (mixPair i j a b c f) = f := by
  have sa (r : Site) (g h : Vector) : spin r (g+h) = spin r g + spin r h := by
    funext x
    simp [spin,S,mul_add]
  have ss (r : Site) (g h : Vector) : spin r (g-h) = spin r g - spin r h := by
    funext x
    simp [spin,S,mul_sub]
  have sc (r : Site) (g : Vector) (z : ℂ) : spin r (z • g) = z • spin r g := by
    funext x
    simp [spin,S]; ring
  have sn (r : Site) (g : Vector) : spin r (-g) = -spin r g := by
    funext x
    simp [spin,S]
  have za (g h : Vector) : zz i j (g+h) = zz i j g + zz i j h := by
    funext x
    simp [zz,dial,mul_add]
  have zs (g h : Vector) : zz i j (g-h) = zz i j g - zz i j h := by
    funext x
    simp [zz,dial,mul_sub]
  have zc (g : Vector) (z : ℂ) : zz i j (z • g) = z • zz i j g := by
    funext x
    simp [zz,dial]; ring
  have order (g : Vector) : spin j (spin i g) = spin i (spin j g) :=
    flip_commute polynomial _ _ _
  simp only [mixPair,sa,ss,sc,sn,za,zs,zc,zself,spin_self,zfirst _ ne,
    zsecond _ ne,neg_neg,order]
  have sp : (a:ℂ)+b = 1 := by exact_mod_cast s
  have pp : (c:ℂ)^2 = a*b := by exact_mod_cast p
  funext x
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
  linear_combination ((a:ℂ)+b+1)*f x*sp + 2*(f x - spin i (spin j f) x)*pp

def coupler (hi : FreeSite i) (hj : FreeSite j) (ne : i ≠ j)
    (a b c : ℝ) (s : a+b=1) (p : c^2=a*b) : Gate where
  op := {
    toFun := mixPair i j a b c
    map_add' f g := by simpa using pair_linear f g i j a b c 1 1
    map_smul' z f := by
      change mixPair i j a b c (z • f) = z • mixPair i j a b c f
      simpa using pair_linear f f i j a b c z 0 }
  iso f := by
    change StillGround.mass (mixPair i j a b c f) = _
    rw [← ofReal_inj,← mass_eq,← mass_eq,pair_herm _ _ hi hj ne,pair_square ne s p]
  conserve f := conserved_pair f hi hj ne a b c

def exchangeSites (hi : FreeSite i) (hj : FreeSite j) (ne : i ≠ j) :=
  coupler hi hj ne (1/2) (1/2) (1/2) (by norm_num) (by norm_num)

def halve (hi : FreeSite i) (hj : FreeSite j) (ne : i ≠ j) :=
  coupler hi hj ne ((1-Real.sqrt 2/2)/2) ((1+Real.sqrt 2/2)/2) (Real.sqrt 2/4)
    (by ring) (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])

theorem count_contacts :
    (contacts K ∪ contacts B).card = 5 ∧
    (contacts B ∪ contacts X₁).card = 4 ∧
    (contacts X₁ ∪ contacts X₂).card = 5 ∧
    (contacts Q ∪ contacts B).card = 5 ∧
    (contacts B ∪ contacts X₂).card = 4 := by decide

end ClockNetwork.Intervene.Relay
