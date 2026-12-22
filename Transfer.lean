import Blocks

noncomputable section
namespace Menu
open Finset
variable {X I : Type} [DecidableEq X] [Fintype I]

def hsize (I : Type) [Fintype I] := (3:ℝ)^(Fintype.card I+1)

def Full (w : X → Row I) (N A : Finset X) :=
  ∑ i : I, M w A (some i)/M w N (some i)

/-- A single event measured in the full menu relative to a common core. -/
theorem event (w : X → Row I) (pos : ∀ x i, 0 < w x i)
    (N R A : Finset X) (B P : Finset (Finset X)) (m : ℕ) (e r b : ℝ)
    (nr : R.Nonempty) (ar : A ⊆ R)
    (test : LocalTV w m e) (ep : 0 ≤ e) (rb : R.card ≤ m)
    (piv : Norms B P (M w) b) (bp : 1 ≤ b)
    (ps : ∀ j ∈ P, j.Nonempty ∧ j ⊆ R)
    (js : ∀ j ∈ B, j.Nonempty ∧ Disjoint R j ∧ R.card+j.card ≤ m)
    (full : M w N = M w R+∑ j ∈ B, M w j)
    (hr : 1 ≤ r) (sz : (B.card:ℝ) ≤ r^2) :
    |Full w N A - (M w A none/M w R none) * Full w N R| ≤
      K b*r^3*(b*(Fintype.card I*e)) := by
  have cp := mp w pos nr
  have up (j) (hj : j ∈ B) := mp w pos (js j hj).1
  have ap (i) : 0 ≤ M w A i := by
    unfold M
    rw [eval_row]
    exact sum_nonneg fun x _ => (pos x _).le
  have small (j) (hj : j ∈ P) (i) : 0 < M w j i ∧ M w j i ≤ M w R i :=
    ⟨mp w pos (ps j hj).1 i, mm w pos (ps j hj).2 i⟩
  have qp : 0 ≤ (Fintype.card I:ℝ)*e := by positivity
  have bb : 0 ≤ b := by linarith
  have qq := le_mul_of_one_le_left qp bp
  have obs (j) (hj : j ∈ B) := tests w test ar (js j hj).2.1 (js j hj).1 (js j hj).2.2
  have u := actual (M w A) (M w R) B (M w) _ b r cp ap (mm w pos ar) up
    (cap piv _ up small cp) (mul_nonneg bb qp) bb hr sz ((test R nr rb A ar).mono qq)
    (predicted piv _ qp (fun j hj => test R nr rb j (ps j hj).2))
    (fun j hj => ((obs j hj).1).mono qq)
    (fun j hj => ((obs j hj).2.1).mono qq)
    (fun j hj => ((obs j hj).2.2).mono qq)
  rw [sum_sub_distrib,← mul_sum,← full] at u
  exact u

theorem transfer (w : X → Row I) (pos : ∀ x i, 0 < w x i)
    (N A Z : Finset X) (m q : ℕ) (e r : ℝ)
    (na : A.Nonempty) (an : A ⊆ N) (zn : Z ⊆ N)
    (order : M w A none ≤ M w Z none)
    (test : LocalTV w m e) (ep : 0 ≤ e)
    (room : (A ∪ Z).card + (Fintype.card I+2)*q ≤ m)
    (hq : 0 < q) (hr : 1 ≤ r) (sz : (N.card:ℝ)+q ≤ r^2*q) :
    Full w N A - Full w N Z ≤
      2*K (hsize I)*r^3*(hsize I*(Fintype.card I*e)) := by
  classical
  let U := A ∪ Z
  have un : U ⊆ N := union_subset an zn
  obtain ⟨B,bu,bj,bd,bc⟩ := partition q hq (N \ U)
  obtain ⟨P,pB,pc,piv⟩ := pivots (univ : Finset (Option I)) B (M w)
  rw [card_univ,Fintype.card_option] at pc piv
  let R := U ∪ P.biUnion id
  have ar : A ⊆ R := subset_union_left.trans subset_union_left
  have zr : Z ⊆ R := subset_union_right.trans subset_union_left
  have nr := na.mono ar
  have sub (j) (hj : j ∈ B) : j ⊆ N \ U := by
    rw [← bu]; exact subset_biUnion_of_mem id hj
  have du (j) (hj : j ∈ B) : Disjoint U j := disjoint_sdiff.mono_right (sub j hj)
  have dp : Disjoint U (P.biUnion id) :=
    (disjoint_biUnion_right _ _ _).mpr (fun j hj => du j (pB hj))
  have capR : R.card+q ≤ m := by
    have h : (P.biUnion id).card ≤ P.card*q := by
      apply card_biUnion_le.trans
      simpa using sum_le_sum (s:=P) (fun j hj => (bj j (pB hj)).2)
    have h1 := (card_union_le U (P.biUnion id)).trans (Nat.add_le_add_left
      (h.trans (Nat.mul_le_mul_right q pc)) _)
    change U.card+_ ≤ _ at room
    rw [show Fintype.card I+2=Fintype.card I+1+1 from rfl,add_mul,one_mul] at room
    exact (Nat.add_le_add_right h1 q).trans (by omega)
  have ps (j) (hj : j ∈ P) : j.Nonempty ∧ j ⊆ R :=
    ⟨(bj j (pB hj)).1,(subset_biUnion_of_mem id hj).trans subset_union_right⟩
  have js (j) (hj : j ∈ B \ P) : j.Nonempty ∧ Disjoint R j ∧ R.card+j.card ≤ m := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
    refine ⟨(bj j h1).1,disjoint_union_left.mpr ⟨du _ h1,?_⟩,
      (Nat.add_le_add_left (bj j h1).2 _).trans capR⟩
    rw [disjoint_biUnion_left]
    exact fun k hk => bd (pB hk) h1 (fun eq => h2 (eq ▸ hk))
  have full : M w N = M w R + ∑ j ∈ B \ P, M w j := by
    have dP : (P : Set (Finset X)).PairwiseDisjoint id :=
      fun _ hi _ hj hne => bd (pB hi) (pB hj) hne
    have eq : M w N = M w U + ∑ j ∈ B, M w j := by
      unfold M
      have f := sum_biUnion (f:=w) bd
      simp only [id_eq,bu] at f
      rw [← f,add_comm,sum_sdiff un]
    have eq2 : M w R = M w U + ∑ j ∈ P, M w j := by
      unfold R M
      rw [sum_union dp,sum_biUnion dP]; rfl
    rw [eq,eq2,add_assoc,add_comm (∑ j ∈ P, M w j),sum_sdiff pB]
  have hr2 : ((B \ P).card:ℝ) ≤ r^2 := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hq : 0 < (q:ℝ))
    apply le_trans _ sz
    exact_mod_cast (Nat.mul_le_mul_right q (card_le_card (show B \ P ⊆ B from sdiff_subset))).trans
      (bc.trans (Nat.add_le_add_right (card_le_card sdiff_subset) q))
  have hnorm : Norms (B \ P) P (M w) (hsize I) :=
    fun l e he hh j hj => piv l e he hh j (mem_sdiff.mp hj).1
  have bp : 1 ≤ hsize I := one_le_pow₀ (by norm_num)
  have get (Y) (hy : Y ⊆ R) := event w pos N R Y (B \ P) P m e r (hsize I)
    nr hy test ep (by omega) hnorm bp ps js full hr hr2
  have cmp := div_le_div_of_nonneg_right order (mp w pos nr none).le
  have nn : 0 ≤ Full w N R := sum_nonneg fun i _ =>
    (div_pos (mp w pos nr _) (mp w pos (na.mono an) _)).le
  linarith [(abs_le.mp (get A ar)).2,(abs_le.mp (get Z zr)).1,
    mul_le_mul_of_nonneg_right cmp nn]

def coverage (w : X → Row I) (N A : Finset X) := Full w N A / Fintype.card I

/-- Unscaled TV tolerance in event form. Any optimal student tie choice works.
    r can be the square root of (4(H+2)+1)n/m. -/
theorem topK [Nonempty I] (w : X → Row I) (pos : ∀ x i, 0 < w x i)
    (N A Z : Finset X) (k m : ℕ) (e r : ℝ)
    (kp : 1 ≤ k) (an : A ⊆ N) (zn : Z ⊆ N) (ak : A.card = k) (zk : Z.card = k)
    (best : ∀ Y ⊆ N, Y.card = k → M w Y none ≤ M w Z none)
    (test : LocalTV w m e) (ep : 0 ≤ e)
    (mn : m ≤ N.card) (room : 4*k+2*Fintype.card I ≤ m)
    (hr : 1 ≤ r) (sz : ((4*((Fintype.card I:ℝ)+2)+1) * N.card) ≤ r^2*m) :
    coverage w N A - coverage w N Z ≤ 2*K (hsize I)*r^3*hsize I*e := by
  let d := Fintype.card I+2
  let q := m/(2*d)
  have dp : 0 < d := by unfold d; omega
  have small : 2*d ≤ m := by unfold d; omega
  have qp : 0 < q := Nat.div_pos small (by omega)
  have capq : 2*d*q ≤ m := Nat.mul_div_le m (2*d)
  have large : m ≤ 4*d*q := by
    have aux := Nat.mod_add_div m (2*d)
    have rem := Nat.mod_lt m (by omega : 0 < 2*d)
    have a : m < 2*d+2*d*q := by unfold q; omega
    nlinarith [Nat.mul_le_mul_left (2*d) qp]
  have rm : (A ∪ Z).card+d*q ≤ m := by
    have : 4*k ≤ m := by omega
    nlinarith [card_union_le A Z]
  have bq : (N.card:ℝ)+q ≤ r^2*q := by
    have mr : (m:ℝ) ≤ 4*((Fintype.card I:ℝ)+2)*q := by exact_mod_cast large
    have nm : (m:ℝ) ≤ N.card := by exact_mod_cast mn
    have mp' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    apply le_of_mul_le_mul_right _ mp'
    linarith [mul_le_mul_of_nonneg_left sz (Nat.cast_nonneg q),
      mul_le_mul_of_nonneg_left mr (Nat.cast_nonneg N.card),
      mul_le_mul_of_nonneg_left nm (Nat.cast_nonneg q)]
  have h := transfer w pos N A Z m q e r (card_pos.mp (by omega)) an zn
    (best A an ak) test ep rm qp hr bq
  unfold coverage
  rw [← sub_div,div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ)<Fintype.card I)]
  exact h.trans_eq (by ring)

#print axioms topK
end Menu
