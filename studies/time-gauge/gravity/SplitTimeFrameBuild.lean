import SplitTimeFrameBase

/-! # Exact clock frames by independent binary time offsets -/
noncomputable section
namespace ADM.Split.Clock
open Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 900000
set_option maxRecDepth 2200

theorem phase_add (e s t : ℝ) : phase e (s+t) = phase e s * phase e t := by
  rw [phase,Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

@[simp] theorem phase_norm (e t : ℝ) : ‖phase e t‖ = 1 := by
  rw [phase,show -Complex.I * (e:ℂ) * (t:ℂ) = ((-(e*t):ℝ):ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp] theorem phase_zero (e : ℝ) : phase e 0 = 1 := by simp [phase]

@[simp] theorem phase_zero_energy (t : ℝ) : phase 0 t = 1 := by simp [phase]

theorem phase_conj_mul (e d t : ℝ) :
    conj (phase e t) * phase d t = phase (d-e) t := by
  unfold phase
  rw [←Complex.exp_conj,←Complex.exp_add,map_mul,map_mul,map_neg,Complex.conj_I,
    Complex.conj_ofReal,Complex.conj_ofReal,Complex.ofReal_sub]
  congr 1
  ring

private theorem phase_neg (e t : ℝ) : phase (-e) t = conj (phase e t) := by
  simpa only [zero_sub,phase_zero_energy,mul_one] using (phase_conj_mul e 0 t).symm

private theorem phase_pi {e : ℝ} (h : e ≠ 0) : phase e (Real.pi / e) = -1 := by
  have he : (e:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  rw [phase,Complex.ofReal_div,
    show -Complex.I * (e:ℂ) * ((Real.pi:ℂ) / (e:ℂ)) = -((Real.pi:ℂ) * Complex.I) by
      field_simp,
    Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one]

private theorem phase_abs_pi {e : ℝ} (h : e ≠ 0) : phase e (Real.pi / |e|) = -1 := by
  rcases lt_or_gt_of_ne h with he | he
  · rw [abs_of_neg he]
    have hx := phase_pi (neg_ne_zero.mpr h)
    rw [phase_neg] at hx
    simpa using congrArg conj hx
  rw [abs_of_pos he,phase_pi h]

variable {m : ℕ} {E : Fin m → ℝ}

/-- Distinct nonzero absolute energy gaps. One switch suffices for each
gap value regardless of its multiplicity or orientation. -/
def gaps (E : Fin m → ℝ) : Finset ℝ :=
  ((univ : Finset (Fin m × Fin m)).image fun p => |E p.2 - E p.1|).erase 0

/-- Each Boolean coordinate independently chooses zero or a half-period. -/
def binaryTime (E : Fin m → ℝ) (x : ↥(gaps E) → Bool) : ℝ :=
  ∑ g : ↥(gaps E), if x g then Real.pi / (g:ℝ) else 0

theorem binaryTime_nonneg (E : Fin m → ℝ) (x : ↥(gaps E) → Bool) :
    0 ≤ binaryTime E x := by
  apply sum_nonneg
  intro g _
  have hg : 0 ≤ (g:ℝ) := by
    obtain ⟨p,_,hp⟩ := mem_image.mp (mem_erase.mp g.property).2
    rw [←hp]
    exact abs_nonneg _
  split
  · exact div_nonneg Real.pi_pos.le hg
  exact le_rfl

private theorem binary_zero {d : ℝ} (hd : |d| ∈ gaps E) :
    ∑ x : ↥(gaps E) → Bool, phase d (binaryTime E x) = 0 := by
  let f (g : ↥(gaps E)) (b : Bool) := phase d (if b then Real.pi / (g:ℝ) else 0)
  have he (x : ↥(gaps E) → Bool) : phase d (binaryTime E x) = ∏ g, f g (x g) := by
    rw [binaryTime,phase,Complex.ofReal_sum,mul_sum,Complex.exp_sum]
    rfl
  simp_rw [he]
  rw [←Fintype.prod_sum f]
  refine prod_eq_zero (mem_univ (⟨|d|,hd⟩ : ↥(gaps E))) ?_
  have h : d ≠ 0 := abs_ne_zero.mp (mem_erase.mp hd).1
  simp [f,phase_abs_pi h]

/-- Enumerate all switch patterns, keeping separate labels for coincident times. -/
def binaryFrame (h : Function.Injective E) : TimeFrame E where
  n := Fintype.card (↥(gaps E) → Bool)
  pos := Fintype.card_pos
  time a := binaryTime E ((Fintype.equivFin _).symm a)
  tight i l := by
    simp_rw [phase_conj_mul]
    by_cases he : i = l
    · subst l
      simp
    rw [if_neg he]
    have hd : E l - E i ≠ 0 := sub_ne_zero.mpr (fun he' => he (h he').symm)
    have hg : |E l - E i| ∈ gaps E :=
      mem_erase.mpr ⟨abs_ne_zero.mpr hd,mem_image.mpr ⟨(i,l),mem_univ _,rfl⟩⟩
    exact ((Fintype.equivFin (↥(gaps E) → Bool)).symm.sum_comp
      (fun x => phase (E l - E i) (binaryTime E x))).trans (binary_zero hg)

theorem binaryFrame_size (h : Function.Injective E) : (binaryFrame h).n = 2 ^ (gaps E).card := by
  change Fintype.card (↥(gaps E) → Bool) = _
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]

theorem binaryFrame_nonneg (h : Function.Injective E) (a : Fin (binaryFrame h).n) :
    0 ≤ (binaryFrame h).time a :=
  binaryTime_nonneg E _

theorem frame_nonempty (h : Function.Injective E) : Nonempty (TimeFrame E) :=
  ⟨binaryFrame h⟩

/-- The common origin of the time labels is arbitrary. -/
def TimeFrame.shift (F : TimeFrame E) (s : ℝ) : TimeFrame E where
  n := F.n
  pos := F.pos
  time a := F.time a + s
  tight i l := by
    have ht := F.tight i l
    simp_rw [phase_conj_mul] at ht ⊢
    simp_rw [phase_add,←sum_mul,ht]
    by_cases he : i = l
    · subst l; simp
    simp [he]

@[simp] theorem TimeFrame.shift_time (F : TimeFrame E) (s : ℝ) (a : Fin F.n) :
    (F.shift s).time a = F.time a + s := rfl

#print axioms phase_add
#print axioms phase_norm
#print axioms phase_zero
#print axioms phase_zero_energy
#print axioms phase_conj_mul
#print axioms gaps
#print axioms binaryTime
#print axioms binaryTime_nonneg
#print axioms binaryFrame
#print axioms binaryFrame_size
#print axioms binaryFrame_nonneg
#print axioms frame_nonempty
#print axioms TimeFrame.shift
#print axioms TimeFrame.shift_time
end ADM.Split.Clock
