import Formal.RingQuarter

/-!
An explicit joint measurement. Quarter-turn rows measure the symmetric
constant and every nonconstant word. One extra row measures the
antisymmetric constant. This version keeps global phase redundancy.
-/
noncomputable section
namespace RingReceiver
open RingQuarter RingProduct RingRows RingGram RingFrames RingHaar RingForest RingCap
open scoped ComplexConjugate

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (R : RingHaar.Ring E)

def light (s : Finset E) : ℂ := if s = ∅ ∨ s = Finset.univ then rootTwo⁻¹ else 1
def dark (s : Finset E) : ℂ :=
  if s = ∅ then rootTwo⁻¹ else if s = Finset.univ then -rootTwo⁻¹ else 0
def amplitude (r : Phase E) (s : Finset E) :=
  (↑(coeff (Phase E)) : ℂ) * light s * phase R r s

abbrev Labels (E : Type) := Option (Phase E)
def rows : Labels E → Finset E → ℂ
  | none => dark
  | some r => amplitude R r

def report : Labels E → Report E
  | none => ⟨fun _ => 1,fun _ => norm_one⟩
  | some r => ⟨fun i => (edge R (point r) i : ℂ),fun _ => Circle.norm_coe _⟩

theorem root_sq : rootTwo^2 = 2 := by
  rw [rootTwo,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]

theorem half : rootTwo⁻¹ * rootTwo⁻¹ = 1/2 := by rw [← sq,inv_pow,root_sq,one_div]

theorem root_bar : conj rootTwo = rootTwo := by simp [rootTwo]

local instance (s t : Finset E) : Decidable (collision s t) := by unfold collision; infer_instance

omit [Nonempty E] in
theorem light_dot (s t : Finset E) :
    ∑ r, conj (amplitude R r s) * amplitude R r t =
      if collision s t then conj (light s) * light t else 0 := by
  classical
  have d : (Fintype.card (Phase E) : ℂ) * (↑(coeff (Phase E)) : ℂ)^2 = 1 := by
    exact_mod_cast coeff_normal (Phase E)
  have eq : ∑ r, conj (amplitude R r s) * amplitude R r t =
      conj (light s) * light t * ((↑(coeff (Phase E)) : ℂ)^2 *
      ∑ r, conj (phase R r s) * phase R r t) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    simp only [amplitude,map_mul,Complex.conj_ofReal]
    ring
  rw [eq]
  split
  · rename_i c
    have term (r : Phase E) : conj (phase R r s) * phase R r t = 1 := by
      rcases c with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [star_square,phase_norm]; norm_num
      · simp [phase_zero,phase_full]
      · simp [phase_zero,phase_full]
    simp only [term,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    rw [mul_comm (_^2),d,mul_one]
  · rename_i c
    rw [orthogonal R c,mul_zero,mul_zero]

theorem complete : Frame (rows R) := by
  classical
  refine entry.mpr ?_
  intro s t
  rw [Fintype.sum_option]
  change conj (dark s) * dark t + (∑ r, conj (amplitude R r s) * amplitude R r t) = _
  rw [light_dot]
  have u : (Finset.univ : Finset E) ≠ ∅ := Finset.univ_nonempty.ne_empty
  by_cases z : s = ∅
  · subst s
    by_cases a : t = ∅
    · subst t
      simp [dark,light,collision,root_bar,half]
      norm_num
    by_cases a' : t = Finset.univ
    · subst t
      simp [dark,light,collision,u,u.symm]
    · simp [dark,collision,a,a',Ne.symm a,u.symm]
  by_cases d : s = Finset.univ
  · subst s
    by_cases a : t = ∅
    · subst t
      simp [dark,light,collision,u,u.symm]
    by_cases a' : t = Finset.univ
    · subst t
      simp [dark,light,collision,root_bar,u,half]
      norm_num
    · simp [dark,collision,u,a,a',Ne.symm a']
  by_cases eq : s = t
  · subst t
    simp [dark,light,collision,z,d]
  · simp [dark,collision,z,d,eq]

omit [Nonempty E] in
theorem bright (r : Phase E) (s : Finset E) :
    response (amplitude R r) s = (↑(coeff (Phase E)) : ℂ) * phase R r s := by
  have h : central (amplitude R r) = (↑(coeff (Phase E)) : ℂ) := by
    simp only [central,amplitude,light,phase_zero,phase_full,true_or,or_true,if_true,mul_one]
    rw [div_eq_mul_inv,add_mul,mul_assoc,half]
    ring
  unfold response
  rw [h]
  split
  · rename_i q
    rcases q with rfl|rfl <;> simp [phase_zero,phase_full]
  · rename_i q
    simp [amplitude,light,q]

theorem invisible (s : Finset E) : response dark s = 0 := by
  have u : (Finset.univ : Finset E) ≠ ∅ := Finset.univ_nonempty.ne_empty
  have d : central (dark (E := E)) = 0 := by simp [central,dark,u]
  unfold response
  rw [d]
  split
  · rfl
  · rename_i h
    simp [dark,not_or.mp h |>.1,not_or.mp h |>.2]

theorem aligned (a : Labels E) : Aligned (rows R a) (report R a) := by
  intro i s hit
  cases a with
  | none => simp [rows,invisible]
  | some r =>
    have d : phase R r s = (edge R (point r) i : ℂ) * phase R r (s.erase i) := by
      unfold phase RingFourier.carrier
      rw [← Finset.mul_prod_erase _ _ hit,Circle.coe_mul]
    simp only [rows,bright,report,d]
    ring

omit [Nonempty E] in
theorem scaled {v : Finset E → ℂ} {U : Report E} (h : Aligned v U) (z : ℂ) :
    Aligned (fun s => z * v s) U := by
  have act (s : Finset E) : response (fun s => z * v s) s = z * response v s := by
    unfold response central
    split <;> ring
  intro i s hit
  rw [act,act,h i s hit]
  ring

end RingReceiver
