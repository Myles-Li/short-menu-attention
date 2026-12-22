import Pivot

noncomputable section
namespace Menu
open Finset

variable {I J : Type} [Fintype I]

def V (b : ℝ) := (1+b)*(1+(1+b)^2)
def C (b : ℝ) := (1+2*b)+2*(1+b)^2+V b
def D (b : ℝ) := 2*(1+b)*((1+b)^2+(1+b)+C b+V b+b)+2*b*V b

lemma squeeze (x y z : I → ℝ) (u v : ℝ)
    (h : ∀ i, |x i-y i| ≤ z i) (hy : |∑ i, y i| ≤ u) (hz : ∑ i, z i ≤ v) :
    |∑ i, x i| ≤ u + v := by
  have a := (abs_sum_le_sum_abs (fun i => x i-y i) univ).trans ((sum_le_sum fun i _ => h i).trans hz)
  rw [sum_sub_distrib] at a
  rw [abs_le] at a hy ⊢
  constructor <;> linarith

theorem moments (x t : I → ℝ) (p s b e : ℝ)
    (xp : ∀ i, 0 ≤ x i) (xu : ∀ i, x i ≤ 1)
    (tp : ∀ i, 0 < t i) (tu : ∀ i, t i ≤ b)
    (pp : 0 ≤ p) (pu : p ≤ 1) (sp : 0 < s) (su : s ≤ b) (ep : 0 ≤ e)
    (base : |∑ i, (x i-p)| ≤ e)
    (lin : |∑ i, (t i-s)| ≤ e)
    (add : |∑ i, (t i/(1+t i)-s/(1+s))| ≤ e)
    (cross : |∑ i, (x i-p)/(1+t i)| ≤ 2*e)
    (del : |∑ i, (t i/(1-x i+t i)-s/(1-p+s))| ≤ e) :
    (∑ i, (t i-s)^2) ≤ V b*e ∧
    |∑ i, (x i-p)*t i| ≤ C b*e ∧
    (∑ i, t i*(x i-p)^2) ≤ D b*e := by
  have bp := sp.trans_le su
  have plus (i) : 0 < 1+t i := by linarith [tp i]
  have F : (∑ i, (t i-s)^2/(1+t i)) =
      (∑ i, (t i-s)) - (1+s)^2 * (∑ i, (t i/(1+t i)-s/(1+s))) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := tp i
    field_simp
    ring
  have bound : (∑ i, (t i-s)^2) ≤ V b*e := by
    calc
      _ ≤ ∑ i, (1+b)*((t i-s)^2/(1+t i)) := by
        refine sum_le_sum fun i _ => ?_
        rw [← mul_div_assoc, le_div_iff₀ (plus i), mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith [tu i]) (sq_nonneg _)
      _ = _ := by rw [← mul_sum,F]
      _ ≤ V b*e := by
        unfold V
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h : (1+s)^2 * (-(∑ i, (t i/(1+t i)-s/(1+s)))) ≤ (1+b)^2*e :=
          mul_le_mul_of_nonneg_left (neg_le.mp (abs_le.mp add).1) (sq_nonneg _)
          |>.trans (mul_le_mul_of_nonneg_right (by gcongr) ep)
        linarith [(abs_le.mp lin).2]
  have mixed : |∑ i, (x i-p)*t i| ≤ C b*e := by
    unfold C
    rw [add_mul]
    apply squeeze _ (fun i => (1+2*s)*(x i-p) - (1+s)^2*((x i-p)/(1+t i)))
      (fun i => (t i-s)^2) _ _ _ _ bound
    · intro i
      have id : (x i-p)*t i-((1+2*s)*(x i-p)-(1+s)^2*((x i-p)/(1+t i))) =
          (x i-p)*((t i-s)^2/(1+t i)) := by
        have := tp i
        field_simp
        ring
      rw [id,abs_mul,abs_of_nonneg (div_nonneg (sq_nonneg _) (plus i).le)]
      have h : |x i-p| ≤ 1 := by rw [abs_le]; constructor <;> linarith [xp i,xu i]
      exact (mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (plus i).le) h).trans
        (div_le_self (sq_nonneg _) (by linarith [tp i]))
    · rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1+2*s), abs_of_nonneg (sq_nonneg (1+s))]
      have h1 := mul_le_mul (show 1+2*s ≤ 1+2*b by linarith) base (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (show (1+s)^2 ≤ (1+b)^2 by gcongr) cross (abs_nonneg _) (sq_nonneg _)
      linarith
  refine ⟨bound,mixed,?_⟩
  let W := 1-p+s
  have wp : 0 < W := by unfold W; linarith
  have wu : W ≤ 1+b := by unfold W; linarith
  have wg (i) : 0 < 1-x i+t i := by linarith [tp i,xu i]
  let g (i : I) := t i*((x i-p)-(t i-s))^2/(1-x i+t i)
  have G : (∑ i, g i) = W^2*(∑ i, (t i/(1-x i+t i)-s/(1-p+s))) -
      W*(∑ i, (t i-s)) - (∑ i, (x i-p)*t i) + (∑ i, (t i-s)^2) + s*(∑ i, (t i-s)) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold g W
    have w := wg i
    unfold W at wp
    field_simp
    ring
  have gb : (∑ i, g i) ≤ ((1+b)^2+(1+b)+C b+V b+b)*e := by
    rw [G]
    have h1 := mul_le_mul (show W^2 ≤ (1+b)^2 by gcongr) del (abs_nonneg _) (sq_nonneg _)
    have h2 := mul_le_mul wu lin (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul su lin (abs_nonneg _) bp.le
    have h4 := mul_le_mul_of_nonneg_left (le_abs_self (∑ i, (t i/(1-x i+t i)-s/(1-p+s)))) (sq_nonneg W)
    have h5 := mul_le_mul_of_nonneg_left (neg_le_abs (∑ i, (t i-s))) wp.le
    have h6 := mul_le_mul_of_nonneg_left (le_abs_self (∑ i, (t i-s))) sp.le
    have hv : 0 ≤ V b*e := by unfold V; positivity
    have hn : 0 ≤ ∑ i, (t i-s)^2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith [h4.trans h1,h5.trans h2,h6.trans h3,(abs_le.mp mixed).1]
  calc
    _ ≤ ∑ i, (2*(1+b)*g i+2*b*(t i-s)^2) := by
      refine sum_le_sum fun i _ => ?_
      have g1 : (1-x i+t i)*g i = t i*((x i-p)-(t i-s))^2 :=
        mul_div_cancel₀ _ (wg i).ne'
      have g0 : 0 ≤ g i := div_nonneg (mul_nonneg (tp i).le (sq_nonneg _)) (wg i).le
      have g2 := mul_le_mul_of_nonneg_right (show 1-x i+t i ≤ 1+b by linarith [xp i,tu i]) g0
      rw [g1] at g2
      linarith [mul_nonneg (tp i).le (sq_nonneg ((x i-p)-2*(t i-s))),
        mul_le_mul_of_nonneg_right (tu i) (sq_nonneg (t i-s))]
    _ ≤ D b*e := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      unfold D
      linarith [mul_le_mul_of_nonneg_left gb (by positivity : 0 ≤ 2*(1+b)),
        mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 2*b)]

end Menu
