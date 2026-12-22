import TV


noncomputable section
namespace Menu
open Finset
variable {X I : Type} [DecidableEq X] [Fintype I]

def constant (I : Type) [Fintype I] :=
  (2*K (hsize I)*hsize I)^2 * (4*(4*((Fintype.card I:ℝ)+2)+1))^3

theorem power [Nonempty I] [Fintype X] (w : X → Row I)
    (pos : ∀ x i, 0 < w x i) (A Z : Finset X) (k m : ℕ) (e : ℝ)
    (kp : 1 ≤ k) (ak : A.card = k) (zk : Z.card = k)
    (best : ∀ Y : Finset X, Y.card = k → M w Y none ≤ M w Z none)
    (test : ∀ S : Finset X, S.Nonempty → S.card ≤ m → tv w S ≤ e) (ep : 0 ≤ e)
    (mn : m ≤ Fintype.card X) (room : 4*k+2*Fintype.card I ≤ m) :
    (max 0 (coverage w univ A - coverage w univ Z))^2 ≤
      constant I * ((Fintype.card X:ℝ)/m)^3 * e^2 := by
  let N := Fintype.card X
  let c := 4*(Fintype.card I+2)+1
  have mp' : 0 < m := by omega
  have cn : 0 < c*N := Nat.mul_pos (by unfold c; omega) (by unfold N; omega)
  have ex : ∃ r : ℕ, c*N ≤ r^2*m := by
    refine ⟨c*N,?_⟩
    have u : c*N ≤ (c*N)^2 := by nlinarith
    exact u.trans (Nat.le_mul_of_pos_right _ mp')
  let r := Nat.find ex
  have hr : c*N ≤ r^2*m := Nat.find_spec ex
  have rp : 1 ≤ r := by
    by_contra! h
    rw [show r = 0 by omega] at hr
    simp at hr
    omega
  have up : r^2*m ≤ 4*(c*N) := by
    by_cases one : r = 1
    · rw [one,one_pow,one_mul]
      have b : N ≤ c*N := Nat.le_mul_of_pos_left _ (by unfold c; omega)
      change m ≤ N at mn
      omega
    have lo : ¬ c*N ≤ (r-1)^2*m := Nat.find_min ex (show r-1 < r by omega)
    have rr : r ≤ 2*(r-1) := by omega
    have b : r^2*m ≤ (2*(r-1))^2*m := Nat.mul_le_mul_right m (Nat.pow_le_pow_left rr _)
    rw [mul_pow,mul_assoc] at b
    norm_num at b
    omega
  have zz := ranking w pos A Z k m e r kp ak zk best test ep mn room
    (by exact_mod_cast rp) (by unfold c N at hr; exact_mod_cast hr)
  have bp := show 0 ≤ hsize I by unfold hsize; positivity
  have cp : 0 ≤ K (hsize I) := by unfold K D C V hsize; positivity
  have up' : (r:ℝ)^2 ≤ 4*(c:ℝ)*((N:ℝ)/m) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    rw [mul_assoc]
    exact_mod_cast up
  have h := pow_le_pow_left₀ (sq_nonneg (r:ℝ)) up' 3
  have h0 := pow_le_pow_left₀ (le_max_left _ _) (max_le (by positivity) zz) 2
  apply h0.trans
  have b := mul_le_mul_of_nonneg_left h (sq_nonneg (2*K (hsize I)*hsize I*e))
  unfold constant
  unfold c N at b
  push_cast at b
  convert b using 1 <;> ring
#print axioms power
end Menu
