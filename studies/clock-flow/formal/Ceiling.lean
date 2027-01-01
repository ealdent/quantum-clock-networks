import ClockFlow.Sharp
import ClockFlow.Decomposition

/-! The weighted runner-up bound, from a single response and positive
calibrations. No permutation or sign choice occurs in the threshold. -/
noncomputable section
namespace ClockFlow.Envelope
open Finset Real
variable {P : Type*} {r : P → ℝ} {S : Matrix P P ℝ} {x : P → ℂ}
    {a b c t u v w : ℝ}

structure Floors (r : P → ℝ) (a b c : ℝ) : Prop where
  pos : 0 < a
  ab : a ≤ b
  bc : b ≤ c
  first : ∀ i, a ≤ arctan (r i)
  second : ∀ i j, i ≠ j → b ≤ arctan (r i) ∨ b ≤ arctan (r j)
  third : ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
    c ≤ arctan (r i) ∨ c ≤ arctan (r j) ∨ c ≤ arctan (r k)

theorem any_order (ha : 0 < a) (ab : a ≤ b) (bc : b ≤ c)
    (p : a ≤ u) (q : a ≤ v) (r : a ≤ w)
    (uv : b ≤ u ∨ b ≤ v) (vw : b ≤ v ∨ b ≤ w) (wu : b ≤ w ∨ b ≤ u)
    (h : c ≤ u ∨ c ≤ v ∨ c ≤ w) (sum : u+v+w ≤ t) (ht : t < π/2) :
    score t u v w ≤ ceiling t a b c := by
  rcases h with h|h|h
  · rw [turn]
    rcases vw with e|e
    · rw [swap_first]
      exact three_bound ha ab bc r e h (by linarith) ht
    exact three_bound ha ab bc q e h (by linarith) ht
  · rw [swap_last]
    rcases wu with e|e
    · exact three_bound ha ab bc p e h (by linarith) ht
    rw [swap_first]
    exact three_bound ha ab bc r e h (by linarith) ht
  rcases uv with e|e
  · rw [swap_first]
    exact three_bound ha ab bc q e h (by linarith) ht
  exact three_bound ha ab bc p e h sum ht

theorem Floors.bound (f : Floors r a b c) (p : ∀ i, 0 < r i) {A B C : Finset P}
    (da : Disjoint A B) (db : Disjoint B C) (dc : Disjoint C A)
    (na : A.Nonempty) (nb : B.Nonempty) (nc : C.Nonempty)
    (sum : angle r A + angle r B + angle r C ≤ t) (ht : t < π/2) :
    score t (angle r A) (angle r B) (angle r C) ≤ ceiling t a b c := by
  obtain ⟨i,hi⟩ := na
  obtain ⟨j,hj⟩ := nb
  obtain ⟨k,hk⟩ := nc
  have mem {l} {D : Finset P} (hl : l ∈ D) : arctan (r l) ≤ angle r D :=
    single_le_sum (f := fun l => arctan (r l)) (fun a _ => (arctan_pos.mpr (p a)).le) hl
  have ij : i ≠ j := fun e => disjoint_left.mp da hi (e.symm ▸ hj)
  have jk : j ≠ k := fun e => disjoint_left.mp db hj (e.symm ▸ hk)
  have ki : k ≠ i := fun e => disjoint_left.mp dc hk (e.symm ▸ hi)
  exact any_order f.pos f.ab f.bc ((f.first i).trans (mem hi)) ((f.first j).trans (mem hj))
    ((f.first k).trans (mem hk))
    ((f.second i j ij).imp (·.trans (mem hi)) (·.trans (mem hj)))
    ((f.second j k jk).imp (·.trans (mem hj)) (·.trans (mem hk)))
    ((f.second k i ki).imp (·.trans (mem hk)) (·.trans (mem hi)))
    ((f.third i j k ij jk ki).imp (·.trans (mem hi))
      (Or.imp (·.trans (mem hj)) (·.trans (mem hk)))) sum ht

variable [Fintype P]

theorem missed (h : Budget r) (s : Census.Signs S) (v : Responds r S x) (cyc : Cyclic S) :
    reading r x ≠ tan (angle r univ) := by
  obtain ⟨i,j,k,ij,jk,ki⟩ := cyc
  obtain ⟨l,_,small⟩ := univ.exists_min_image r ⟨i,mem_univ _⟩
  intro eq
  let m := min 1 (r l)
  have p : 0 < m := lt_min one_pos (h.pos l)
  have lower : ∀ i, m ≤ r i := fun i => (min_le_right 1 _).trans (small i (mem_univ i))
  have near : limit r univ - reading r x < m^3/4 := by rw [tangent_limit,eq,sub_self]; positivity
  have q := @slopes P _ r S x m h.safe s v p (min_le_left _ _) lower near
  exact lt_asymm (q ij) (lt_trans (q jk) (q ki))

omit [Fintype P] in
theorem nonempty_of_angle {D : Finset P} (h : sin (angle r D) ≠ 0) : D.Nonempty := by
  rcases D.eq_empty_or_nonempty with e|n
  · exact False.elim (h (by simp [e,angle]))
  exact n

variable [DecidableEq P]

theorem rival_bound (h : Budget r) (s : Census.Signs S) (v : Responds r S x)
    (cyc : Cyclic S) (best : Rival r S x) (f : Floors r a b c) :
    reading r x ≤ ceiling (angle r univ) a b c := by
  obtain ⟨L,A,B,C,R,all,d,l,e,g,k,m⟩ := rival_form h.safe s v cyc best
  have q := d.result s l e g k m
  dsimp only at q
  rw [all] at q
  have sum := d.angle s r
  rw [all] at sum
  have le : angle r A + angle r B + angle r C ≤ angle r univ := by
    linarith [angle_nonneg h.pos L,angle_nonneg h.pos R]
  have val : reading r x = score (angle r univ) (angle r A) (angle r B) (angle r C) :=
    transfer_reading v q (score_pos (angle_nonneg h.pos A) (angle_nonneg h.pos B)
      (angle_nonneg h.pos C) le h.small)
  have nz : loss (angle r A) (angle r B) (angle r C) ≠ 0 := by
    intro z
    apply missed h s v cyc
    simp [val,score,num,den,z,tan_eq_sin_div_cos]
  simp only [loss,mul_ne_zero_iff] at nz
  rw [val]
  exact f.bound h.pos (d.ab.disjoint s) (d.bc.disjoint s) (d.ca.disjoint s)
    (nonempty_of_angle nz.1.1.2) (nonempty_of_angle nz.1.2) (nonempty_of_angle nz.2) le h.small

omit [DecidableEq P] in
theorem triangle_ceiling (h : Budget r) (s : Census.Signs S) (v : Responds r S x)
    (cyc : Cyclic S) (f : Floors r a b c) :
    reading r x ≤ ceiling (angle r univ) a b c := by
  classical
  obtain ⟨T,y,d,e,w,z,l⟩ := rival_dominates h.safe s cyc v
  exact l.trans (rival_bound h d w e z f)

omit [DecidableEq P] in
theorem sharp_test (h : Budget r) (s : Census.Signs S) (v : Responds r S x)
    (f : Floors r a b c) (gt : ceiling (angle r univ) a b c < reading r x) :
    ∃ l, Line (kernel S) Complex.I l := by
  classical
  exact ordered_of_acyclic s fun e => gt.not_ge (triangle_ceiling h s v e f)

end ClockFlow.Envelope
