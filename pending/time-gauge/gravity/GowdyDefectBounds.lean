import GowdyDefectGradients

/-! # Bounded first derivatives at strictly positive areal times -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300


variable {z : Point} {f g : Sample → ℝ}

theorem Bdd.sub (hf : Bdd z f) (hg : Bdd z g) :
    Bdd z (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Bdd.square (h : Bdd z f) : Bdd z (fun y => f y^2) := by
  simpa only [sq] using h.mul h

theorem Bdd.compact (h : ∀ p : Point, 0 < p.1 → Bdd p f)
    {D : Set Point} (hc : IsCompact D) (hd : D ⊆ halfPlane) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ p ∈ D, |f (n,p)| ≤ C := by
  apply hc.induction_on (p:=fun S => ∃ C : ℝ, ∀ᶠ n in atTop, ∀ p ∈ S, |f (n,p)| ≤ C)
  · exact ⟨0,by simp⟩
  · rintro S T hs ⟨C,hC⟩
    exact ⟨C,hC.mono fun _ hn p hp => hn p (hs hp)⟩
  · rintro S T ⟨C,hC⟩ ⟨E,hE⟩
    refine ⟨max C E,?_⟩
    filter_upwards [hC,hE] with n hn hm
    rintro p (hp|hp)
    · exact (hn p hp).trans (le_max_left _ _)
    exact (hm p hp).trans (le_max_right _ _)
  intro p hp
  obtain ⟨C,hC⟩ := h p (hd hp)
  obtain ⟨P,hP,Q,hQ,hb⟩ := eventually_prod_iff.mp hC
  exact ⟨{q | Q q},mem_nhdsWithin_of_mem_nhds hQ,C,hP.mono fun _ hn _ hq => hb hn hq⟩

variable (A : ℝ) (i a : Four)

theorem phi_bdd (hz : 0 < z.1) :
    Bdd z (fun y => partialD i (phi A y.1) y.2) := by
  have h := Bdd.of_limit (((at_half (partial_smooth i (low A).smooth_q).cont z hz).tendsto).comp
    (at_point z))
  have hb : Bdd z (fun y => partialD i (high A y.1).q y.2) := by
    obtain ⟨_,hp,hu,_⟩ := high_bounds A hz
    fin_cases i
    · have hi := Bdd.of_limit ((at_time z).inv₀ hz.ne')
      refine (hp.mul hi).congr ?_
      filter_upwards [positive hz] with y hy
      exact (div_eq_mul_inv _ _).symm.trans ((high A y.1).dt_q hy y.2.2).symm
    · exact hu.congr (Eventually.of_forall fun y => ((high A y.1).dx_q y.2.1 y.2.2).symm)
    · exact Bdd.const z 0
    exact Bdd.const z 0
  exact (h.add hb).congr ((positive hz).mono fun y hy => (partial_sum A i y.1 y.2 hy).symm)

theorem gamma_bdd (hz : 0 < z.1) :
    Bdd z (fun y => partialD i (gamma A y.1) y.2) := by
  have ht := Bdd.of_limit (at_time z)
  have hp : Bdd z (fun y => dt (phi A y.1) y.2) := phi_bdd A 0 hz
  have hq : Bdd z (fun y => dx (phi A y.1) y.2) := phi_bdd A 1 hz
  fin_cases i
  · have hu := Bdd.of_limit ((at_time z).div_const 2)
    exact (hu.mul (hp.square.add hq.square)).congr
      ((positive hz).mono fun y hy => (reduced A y.1 y.2 hy).2.1.symm)
  · exact ((ht.mul hp).mul hq).congr
      ((positive hz).mono fun y hy => (reduced A y.1 y.2 hy).2.2.symm)
  · exact Bdd.const z 0
  exact Bdd.const z 0

/-- Relative diagonal derivatives of the four-metric, in t,x,y,z order. -/
def rates (φ γ : Field) (i a : Four) (p : Point) : ℝ :=
  ![partialD i γ p - partialD i φ p,partialD i γ p - partialD i φ p,
    2*temporal i / p.1 - partialD i φ p,partialD i φ p] a

theorem rates_bdd (hz : 0 < z.1) :
    Bdd z (fun y => rates (phi A y.1) (gamma A y.1) i a y.2) := by
  have hp := phi_bdd A i hz
  have hg := gamma_bdd A i hz
  fin_cases a
  · exact hg.sub hp
  · exact hg.sub hp
  · exact (Bdd.of_limit (tendsto_const_nhds.div (at_time z) hz.ne')).sub hp
  exact hp

theorem rate_formula {φ γ : Field} (hφ : Regular φ) (hγ : Regular γ) (p : Point)
    (hp : 0 < p.1) :
    partialD i (metric φ γ a a) p = rates φ γ i a p * diagonalData φ γ a p := by
  have ht : dt (base φ γ) p = _ := (base_t hφ p hp hγ).deriv
  have hx : dx (base φ γ) p = _ := (base_x hφ p hp hγ).deriv
  have hy : dt (fiberY φ) p = _ := (fiberY_t hφ p hp).deriv
  have hy' : dx (fiberY φ) p = _ := (fiberY_x hφ p hp).deriv
  have hz : dt (fiberZ φ) p = _ := (fiberZ_t hφ p hp).deriv
  have hz' : dx (fiberZ φ) p = _ := (fiberZ_x hφ p hp).deriv
  fin_cases i <;> fin_cases a <;>
    simp [rates,temporal,partialD,metric,diagonal,diagonalData,ht,hx,hy,hy',hz,hz',
      At,Ax,Bt,Bx,Ct,Cx] <;> ring_nf <;> exact Or.inl True.intro

theorem metric_bdd (b : Four) (hz : 0 < z.1) :
    Bdd z (fun y => partialD i (metric (phi A y.1) (gamma A y.1) a b) y.2) := by
  by_cases he : a = b
  · subst b
    exact ((rates_bdd A i a hz).mul (Bdd.of_limit (diagonal_limit A hz a))).congr
      ((positive hz).mono fun y hy => (rate_formula i a (smooth_phi A y.1).regular
        (smooth_gamma A y.1).regular y.2 hy).symm)
  fin_cases i <;> simp [partialD,metric,diagonal,he] <;> exact Bdd.const z 0

theorem metric_gradient_bound (b : Four) {D : Set Point} (hc : IsCompact D) (hd : D ⊆ halfPlane) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ p ∈ D,
      |partialD i (metric (phi A n) (gamma A n) a b) p| ≤ C :=
  Bdd.compact (f:=fun y => partialD i (metric (phi A y.1) (gamma A y.1) a b) y.2)
    (fun _ => metric_bdd A i a b) hc hd

#print axioms rate_formula
#print axioms metric_gradient_bound

end ADM.Gowdy.Defect
