import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

noncomputable section
namespace Menu
open Finset

/-- A norming set selected by scalar pivots. No rank hypothesis. -/
theorem pivots {I J : Type} [DecidableEq I] [DecidableEq J]
    (D : Finset I) (B : Finset J) (v : J → I → ℝ) :
    ∃ C ⊆ B, C.card ≤ D.card ∧ ∀ (a : I → ℝ) (e : ℝ), 0 ≤ e →
    (∀ j ∈ C, |∑ i ∈ D, a i * v j i| ≤ e) →
    ∀ j ∈ B, |∑ i ∈ D, a i * v j i| ≤ (3:ℝ)^D.card * e := by
  induction D using Finset.induction_on generalizing v with
  | empty => exact ⟨∅, empty_subset _, le_rfl, fun a e he _ j _ => by simpa⟩
  | @insert i D hi ih =>
    by_cases hB : B.Nonempty
    · obtain ⟨p,hp,hm⟩ := exists_max_image B (fun j => |v j i|) hB
      let r (j : J) := v j i / v p i
      have hr (j) (hj : j ∈ B) : |r j| ≤ 1 ∧ v j i = r j * v p i := by
        have h := hm j hj
        unfold r
        by_cases h0 : v p i = 0
        · rw [h0, abs_zero] at h
          have hj0 := abs_nonpos_iff.mp h
          simp [hj0]
        · rw [abs_div]
          exact ⟨(div_le_one (abs_pos.mpr h0)).mpr h,(div_mul_cancel₀ _ h0).symm⟩
      let u (j : J) (k : I) := v j k - r j * v p k
      obtain ⟨C,hC,hc,step⟩ := ih u
      refine ⟨insert p C, insert_subset hp hC, ?_, ?_⟩
      · rw [card_insert_of_notMem hi]
        exact (card_insert_le _ _).trans (Nat.add_le_add_right hc _)
      intro a e he h j hj
      let F (l : J) := ∑ k ∈ insert i D, a k * v l k
      have eq (l) (hl : l ∈ B) :
          (∑ k ∈ D, a k * u l k) = F l - r l * F p := by
        unfold F
        rw [sum_insert hi, sum_insert hi, (hr l hl).2, mul_add (r l), mul_sum]
        simp only [u,mul_sub,sum_sub_distrib]
        have aux : (∑ k ∈ D, a k * (r l * v p k)) = ∑ k ∈ D, r l * (a k * v p k) :=
          sum_congr rfl fun k _ => by ring
        rw [aux]
        ring
      have bd (l) (hl : l ∈ B) : |r l * F p| ≤ e := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hr l hl).1).trans
          (h p (mem_insert_self _ _))
      have small (l) (hl : l ∈ C) : |∑ k ∈ D, a k * u l k| ≤ 2 * e := by
        rw [eq l (hC hl),two_mul]
        exact (abs_sub _ _).trans (add_le_add (h l (mem_insert_of_mem hl)) (bd l (hC hl)))
      have big := step a (2*e) (by positivity) small j hj
      rw [eq j hj] at big
      rw [card_insert_of_notMem hi,pow_succ]
      change |F j| ≤ _
      have h3 : 1 ≤ (3:ℝ)^D.card := one_le_pow₀ (by norm_num)
      have h4 := abs_add_le (F j - r j * F p) (r j * F p)
      rw [sub_add_cancel] at h4
      nlinarith [bd j hj]
    · rw [not_nonempty_iff_eq_empty.mp hB]
      exact ⟨∅,empty_subset _,by simp,by simp⟩

end Menu
