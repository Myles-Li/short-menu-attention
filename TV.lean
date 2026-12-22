import Transfer
noncomputable section
open Finset
namespace Menu
variable {X I : Type} [DecidableEq X] [Fintype I]

def discrepancy (w : X → Row I) (S : Finset X) (x : X) :=
  ∑ i : I, (w x (some i)/M w S (some i)-w x none/M w S none)

def tv (w : X → Row I) (S : Finset X) :=
  (∑ x ∈ S, |discrepancy w S x|)/(2*Fintype.card I)

theorem toEvents [Nonempty I] (w : X → Row I) (pos : ∀ x i, 0 < w x i)
    (m : ℕ) (e : ℝ)
    (h : ∀ S : Finset X, S.Nonempty → S.card ≤ m → tv w S ≤ e) : LocalTV w m e := by
  intro S ns sm A sub
  have E (Y) : ∑ x ∈ Y, discrepancy w S x =
      ∑ i : I, (M w Y (some i)/M w S (some i)-M w Y none/M w S none) := by
    unfold discrepancy
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_sub_distrib]
    unfold M
    simp only [eval_row,div_eq_mul_inv,sum_mul]
  have z : ∑ x ∈ S, discrepancy w S x = 0 := by
    rw [E]
    apply sum_eq_zero
    intro i _
    rw [div_self (mp w pos ns _).ne',div_self (mp w pos ns _).ne',sub_self]
  have t := h S ns sm
  unfold tv at t
  have cp : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ (by positivity),← sum_sdiff sub] at t
  have u := sum_sdiff (f:=discrepancy w S) sub
  rw [z,← eq_neg_iff_add_eq_zero] at u
  have b := abs_sum_le_sum_abs (discrepancy w S) (S \ A)
  rw [u, abs_neg] at b
  unfold Obs
  rw [← E]
  linarith [abs_sum_le_sum_abs (discrepancy w S) A]

/-- Original finite menu guarantee. The choice Z maximizes student mass.
    A can even be a non-optimal competing list. -/
theorem ranking [Nonempty I] [Fintype X] (w : X → Row I)
    (pos : ∀ x i, 0 < w x i) (A Z : Finset X) (k m : ℕ) (e r : ℝ)
    (kp : 1 ≤ k) (ak : A.card = k) (zk : Z.card = k)
    (best : ∀ Y : Finset X, Y.card = k → M w Y none ≤ M w Z none)
    (test : ∀ S : Finset X, S.Nonempty → S.card ≤ m → tv w S ≤ e) (ep : 0 ≤ e)
    (mn : m ≤ Fintype.card X) (room : 4*k+2*Fintype.card I ≤ m)
    (hr : 1 ≤ r) (sz : (4*((Fintype.card I:ℝ)+2)+1)*Fintype.card X ≤ r^2*m) :
    coverage w univ A - coverage w univ Z ≤ 2*K (hsize I)*r^3*hsize I*e :=
  topK w pos univ A Z k m e r kp (subset_univ _) (subset_univ _) ak zk
    (fun Y _ => best Y) (toEvents w pos m e test) ep (by simpa) room hr (by simpa)

#print axioms ranking
end Menu
