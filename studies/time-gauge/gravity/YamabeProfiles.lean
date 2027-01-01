import YamabeMonotone

/-! Explicit realizations of the mixed equations, starting at the flat
shape. The profile equation supplies a lapse and is also necessary along
any admissible smooth motion at the level of base variations. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open ShapeTime (run rate dir_real expField d_exp jet_exp_mul scale_project drift_eq)

theorem dir_exp (X : Vec R) (f : R) :
    chart.dir X (expField f) = expField f * chart.dir X f := by
  rw [Electric.Chart.dir,Electric.Chart.dir,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [d_exp,mul_left_comm]

variable {X : ℝ → Vec R} {Z : ℝ → Q} {c : ℝ} {N T : ℝ → R}

theorem Moves.with_profile (h : Moves X Z) (c : ℝ)
    (ht : ∀ t, JetVariation (fun s => T (t+s)) (chart.dir (X t) (T t) + N t)) :
    Drifts (fun t => run (rate c) (Z t) (T t)) c N X := by
  intro t j
  rw [map_add,tangent_X,project_pack _ (Symbol.v_sym _ _ _),drift_eq,scale_project]
  rcases j with _ | ⟨i,j⟩
  · change JetVariation (fun s => phi (Z (t+s))) (chart.dir (X t) (phi (Z t)) + 0)
    rw [add_zero]
    exact (moves_iff.mp h).1 t
  let a := 4 * rate c / 3
  have ea : -c/2 = a := by unfold a rate; ring
  change JetVariation
    (fun s => expField (a • T (t+s)) * (g (Z (t+s))).q i j)
    (lie chart (X t) (expField (a • T t) • (g (Z t)).q) i j +
      ((-c/2:ℝ) • N t) * (expField (a • T t) * (g (Z t)).q i j))
  have e := jet_exp_mul ((ht t).smul a) ((moves_iff.mp h).2 t i j)
  rw [add_zero] at e
  rw [Symbol.lie_scale,dir_exp,dir_real,ea]
  convert e using 1
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,smul_add]
  ring

theorem profile_from_flat (hp : CompleteShift X) (hc : c ≠ 0) (φ : R)
    (ht : ∀ t, JetVariation (fun s => T (t+s)) (chart.dir (X t) (T t) + N t)) :
    ∃ Z : ℝ → Q, Drifts Z c N X ∧ phi (Z 0) = φ ∧
      ∀ t, Admits (Z t) ∧ clock (rate c) (Z t) = T t := by
  have hr : rate c ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hc) (by norm_num)
  obtain ⟨Y,hy,e⟩ := hp.through 0 (flat φ)
  have hy0 : UnitMetric (Y 0) 0 := by rw [e]; exact flat_unit φ
  refine ⟨_,hy.with_profile c ht,?_,fun t => ?_⟩
  · change phi (Y 0) = φ
    rw [e,flat_phi]
  have hu := hy.unit hp.covers hy0 t
  exact ⟨run_admits hu.admits _ _,by
    rw [run_clock hr hu.admits,clock_zero hu,zero_add]⟩

theorem advected_profile (ha : Advected X T) (hn : Advected X N) (t : ℝ) :
    JetVariation (fun s => T (t+s) + (t+s) • N (t+s))
      (chart.dir (X t) (T t + t • N t) + N t) := by
  have d := (ha t).add ((JetVariation.line (t • (1:R)) 1).mul (hn t))
  simp only [← _root_.add_smul,zero_smul,add_zero,smul_mul_assoc,one_mul] at d
  rw [Electric.Chart.dir_add,dir_real,add_assoc,add_comm (t • _)]
  exact d

theorem sheared_profiles (p : Shear.Profile) (hc : c ≠ 0) (φ A B : R) :
    ∃ Z : ℝ → Q, Drifts Z c (fun t => Shear.move p t B) (shearing p) ∧ phi (Z 0) = φ ∧
      ∀ t, Admits (Z t) ∧ clock (rate c) (Z t) = Shear.move p t A + t • Shear.move p t B := by
  have he (f : R) : Advected (shearing p) (fun t => Shear.move p t f) :=
    (moves_iff.mp (shear_moves p (flat f))).1
  exact profile_from_flat (T:=fun t => Shear.move p t A + t • Shear.move p t B)
    (N:=fun t => Shear.move p t B) (shear_complete p) hc φ (advected_profile (he A) (he B))

#print axioms Moves.with_profile
#print axioms profile_from_flat
#print axioms sheared_profiles
end ADM.Quantum.Yamabe
