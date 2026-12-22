import Local
open Finset
noncomputable section
namespace Menu
variable {X I : Type} [DecidableEq X]

/-- Split off menu blocks. -/
theorem partition (q : ℕ) (hq : 0 < q) (T : Finset X) :
    ∃ B : Finset (Finset X), (B.biUnion id = T) ∧
       (∀ j ∈ B, j.Nonempty ∧ j.card ≤ q) ∧
       (B : Set (Finset X)).PairwiseDisjoint id ∧ B.card*q ≤ T.card+q := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : q < T.card
    · obtain ⟨j,hj,cj⟩ := exists_subset_card_eq h.le
      have nj : j.Nonempty := card_pos.mp (by omega)
      have ds : Disjoint j (T \ j) := disjoint_sdiff
      have ct : (T \ j).card = T.card-q := by rw [card_sdiff_of_subset hj,cj]
      obtain ⟨B,u,m,d,z⟩ := ih (T \ j) ((ssubset_iff_of_subset (sdiff_subset)).mpr (by
        obtain ⟨x,hx⟩ := nj
        exact ⟨x,hj hx,fun hc => (mem_sdiff.mp hc).2 hx⟩))
      have db (k) (hk : k ∈ B) : Disjoint j k := by
        apply ds.mono_right
        rw [← u]
        exact subset_biUnion_of_mem id hk
      have nb : j ∉ B := fun hh => nj.ne_empty (disjoint_self.mp (db j hh))
      refine ⟨insert j B,?_,?_,?_,?_⟩
      · rw [biUnion_insert,u,id_eq,union_sdiff_of_subset hj]
      · intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact ⟨nj,cj.le⟩
        · exact m k hk
      · intro k hk l hl hne
        rcases mem_insert.mp hk with rfl|hk1 <;> rcases mem_insert.mp hl with rfl|hl1
        · exact False.elim (hne rfl)
        · exact db _ hl1
        · exact (db _ hk1).symm
        · exact d hk1 hl1 hne
      · rw [card_insert_of_notMem nb,add_mul,one_mul]
        omega
    · by_cases h0 : T.Nonempty
      · exact ⟨{T},by simp,by simpa using And.intro h0 (le_of_not_gt h),by simp,by simp⟩
      · rw [not_nonempty_iff_eq_empty.mp h0]
        exact ⟨∅,by simp,by simp,by simp,by simp⟩


def M (w : X → Row I) (T : Finset X) := ∑ x ∈ T, w x

variable [Fintype I]

omit [Fintype I] [DecidableEq X] in
theorem mp (w : X → Row I) (pos : ∀ x i, 0 < w x i) {T : Finset X}
    (h : T.Nonempty) (i : Option I) : 0 < M w T i := by
  unfold M
  rw [eval_row]
  exact sum_pos (fun x _ => pos x i) h

omit [Fintype I] [DecidableEq X] in
theorem mm (w : X → Row I) (pos : ∀ x i, 0 < w x i) {A T : Finset X}
    (h : A ⊆ T) (i : Option I) : M w A i ≤ M w T i := by
  unfold M
  rw [eval_row,eval_row]
  exact sum_le_sum_of_subset_of_nonneg h (fun x _ _ => (pos x i).le)

def LocalTV (w : X → Row I) (m : ℕ) (e : ℝ) :=
  ∀ S : Finset X, S.Nonempty → S.card ≤ m → ∀ A ⊆ S,
    Obs (M w A) (M w S) (Fintype.card I * e)

theorem tests (w : X → Row I) {m : ℕ} {e : ℝ} (test : LocalTV w m e)
    {R A j : Finset X} (sub : A ⊆ R) (dj : Disjoint R j) (nj : j.Nonempty)
    (sz : R.card+j.card ≤ m) :
    Obs (M w j) (M w R+M w j) (Fintype.card I * e) ∧
    Obs (M w A) (M w R+M w j) (Fintype.card I * e) ∧
    Obs (M w j) (M w R-M w A+M w j) (Fintype.card I * e) := by
  have t := test (R ∪ j) (nj.mono subset_union_right) ((card_union_le _ _).trans sz)
  have g := test ((R \ A) ∪ j) (nj.mono subset_union_right)
    ((card_union_le _ _).trans ((Nat.add_le_add_right (card_le_card sdiff_subset) _).trans sz))
  unfold M at *
  rw [sum_union dj] at t
  rw [sum_union (dj.mono_left sdiff_subset),sum_sdiff_eq_sub sub] at g
  exact ⟨t _ subset_union_right, t _ (sub.trans subset_union_left),g _ subset_union_right⟩
end Menu
