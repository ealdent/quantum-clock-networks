import GraphPair

/-! # Isolate an arbitrary local density in the common graph limit -/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler ContactOrder
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1050000

variable {u : Interaction} {Λ : ℝ} {p : Wave} {T : Q → R → R}

theorem Family.sub {F G : ℕ → Wave} {a b : Wave} (hf : Family F a) (hg : Family G b) :
    Family (fun k => F k - G k) (a-b) := by
  have e (p : Wave) : (-1:ℂ) • p = -p := by
    apply Subtype.ext
    funext z
    change (-1:ℂ) * p.val z = -p.val z
    ring
  have t := hf.add (hg.scale (-1:ℂ))
  simp only [e,← sub_eq_add_neg] at t
  exact t

theorem ContactTerm.step (ht : ContactTerm u Λ p T) :
    ContactTerm u Λ p (fun z => lower (T z)) := by
  intro f h
  obtain ⟨F,hF,eF⟩ := ht (sn 0*f) (cs 0*h)
  obtain ⟨G,hG,eG⟩ := ht (cs 0*f) (sn 0*h)
  have hfg := hF.sub hG
  rw [sub_zero] at hfg
  refine ⟨_,hfg, fun N => ?_⟩
  obtain ⟨J,hJ,eJ⟩ := eF N
  obtain ⟨K,hK,eK⟩ := eG N
  have he := hJ.sub hK
  rw [sub_zero] at he
  refine ⟨_,he,fun k z => ?_⟩
  have e : (h*mode k)*lower (T z) (normalSpeed N * (f * mode k)) =
      (cs 0*h*mode k) * T z (normalSpeed N * (sn 0*f*mode k)) -
      (sn 0*h*mode k) * T z (normalSpeed N * (cs 0*f*mode k)) := by
    rw [lower, show sn 0 * (normalSpeed N * (f * mode k)) =
        normalSpeed N * (sn 0*f*mode k) by ring,
      show cs 0 * (normalSpeed N * (f * mode k)) =
        normalSpeed N * (cs 0*f*mode k) by ring]
    ring
  rw [map_sub, Submodule.coe_sub, Pi.sub_apply, eJ, eK, Submodule.coe_sub, Pi.sub_apply,
    e, map_sub, Complex.ofReal_sub]
  ring

theorem ContactTerm.repeated (ht : ContactTerm u Λ p T) (n : ℕ) :
    ContactTerm u Λ p (fun z => cut n (T z)) := by
  induction n with
  | zero => exact ht
  | succ n ih => exact ih.step

def compensated (a : L) := region.constant (algebraMap ℝ R (-4/3)) * metric.w * a

theorem principal_integral (a : L) (N : R) (n k : ℕ) (z : Q) :
    avg ((1 * mode k) * (region.read z (compensated a) *
      ((n.factorial:R) * (ContactOrder.slope z * (normalSpeed N * (1 * mode k)))))) =
    (n.factorial:ℝ)/2 * region.calculus.value z
      (region.constant (mode k * mode k) * weighted a N) := by
  change _ = _ * avg (region.read z _)
  rw [← smul_eq_mul ((n.factorial:ℝ)/2), ← map_smul]
  apply congrArg avg
  simp only [normalSpeed, weighted, compensated, ContactOrder.slope, map_mul, Region.read_const, read_w]
  apply eval_ext
  intro x
  have e := congrArg (eval x) (g z).volume
  rw [map_mul, map_one] at e
  simp only [map_smul, map_mul, map_natCast, map_one, smul_eq_mul]
  rw [show eval x (algebraMap ℝ R (-4/3)) = -4/3 from rfl,
    show eval x (algebraMap ℝ R (3/2)) = 3/2 from rfl,
    show eval x (algebraMap ℝ R (-1/4)) = -1/4 from rfl]
  linear_combination (n.factorial * eval x (mode k)^2 * eval x N *
    eval x (region.read z a) / 2) * e

/-- A vertical output over the zero input, simultaneous in all lapses. -/
def Reach (u : Interaction) (Λ : ℝ) (Y : R → Wave) : Prop :=
  ∃ F : ℕ → Wave, Family F 0 ∧ ∀ N : R, Family (fun k => H u Λ N (F k)) (Y N)

theorem Reach.add {Y Z : R → Wave} (h : Reach u Λ Y) (g : Reach u Λ Z) :
    Reach u Λ (fun N => Y N + Z N) := by
  obtain ⟨F,hF,eF⟩ := h
  obtain ⟨G,hG,eG⟩ := g
  exact ⟨fun k => F k + G k,by simpa only [add_zero] using hF.add hG,
    fun N => by simp only [map_add]; exact (eF N).add (eG N)⟩

theorem Reach.scale {Y : R → Wave} (h : Reach u Λ Y) (c : ℂ) :
    Reach u Λ (fun N => c • Y N) := by
  obtain ⟨F,hF,eF⟩ := h
  exact ⟨fun k => c • F k,by simpa only [smul_zero] using hF.scale c,
    fun N => by simp only [map_smul]; exact (eF N).scale c⟩

theorem arbitrary_density (u : Interaction) (Λ : ℝ) (a : L) (p : Wave) :
    Reach u Λ (fun N => mult (weighted a N) p) := by
  obtain ⟨b,n,ht⟩ := ContactOrder.top (compensated a)
  obtain ⟨F,hF,eF⟩ := (contact_base u Λ p b).repeated n 1 1
  have h : Reach u Λ (fun N => (-(n.factorial:ℂ)/2) • mult (weighted a N) p) := by
    refine ⟨F,hF,fun N => ?_⟩
    obtain ⟨E,hE,eE⟩ := eF N
    have eq (k : ℕ) : H u Λ N (F k) = E k + (-(n.factorial:ℂ)) •
        mult (region.constant (mode k * mode k) * weighted a N) p := by
      apply Subtype.ext
      funext z
      rw [eE]
      dsimp only
      rw [ht, principal_integral, Submodule.coe_add, Pi.add_apply,
        Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mult_apply]
      push_cast
      ring
    have hh := hE.add (((Family.fixed p).weight Smearing.square (weighted a N)).scale
      (-(n.factorial:ℂ)))
    simp only [Smearing.square, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      zero_add, smul_smul, show -(n.factorial:ℂ) * (1/2) = -(n.factorial:ℂ)/2 by ring] at hh
    simp only [eq]
    exact hh
  have hn : -(n.factorial:ℂ)/2 ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast Nat.factorial_ne_zero n)) (by norm_num)
  simpa only [inv_smul_smul₀ hn] using h.scale (-(n.factorial:ℂ)/2)⁻¹

#print axioms ContactTerm.step
#print axioms ContactTerm.repeated
#print axioms principal_integral
#print axioms Reach.add
#print axioms Reach.scale
#print axioms arbitrary_density
end ADM.Quantum.HJ.Oscillation
