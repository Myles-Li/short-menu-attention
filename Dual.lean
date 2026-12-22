import Pivot
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
noncomputable section
namespace Menu
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/- Deleting j builds a test large on j and nearly orthogonal to all other groups. -/
omit [DecidableEq I] [Nonempty I] in
theorem dual_pair (y z : I → ℝ) (q r e : ℝ) (hq : 0 ≤ q)
    (base : |∑ i, (z i-r)| ≤ e)
    (del : |∑ i, (z i/(1-y i)-r/(1-q))| ≤ e)
    (strict : q < 1) (ys : ∀ i, y i < 1) :
    |∑ i, z i * ((1-q)*((y i-q)/(1-y i)))| ≤ 2*e := by
  have h (i) : z i * ((1-q)*((y i-q)/(1-y i))) =
      (1-q)*((1-q)*(z i/(1-y i)-r/(1-q))-(z i-r)) := by
    have a := ys i
    have b : 0 < 1-q := by linarith
    have c : 0 < 1-y i := by linarith
    field_simp
    ring
  simp_rw [h,← mul_sum,sum_sub_distrib,← mul_sum]
  have t : |1-q| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) t).trans
  apply (abs_sub _ _).trans
  rw [abs_mul,two_mul]
  rw [sum_sub_distrib] at base
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) t).trans del) base

omit [DecidableEq I] [Nonempty I] in
theorem diagonal (y : I → ℝ) (q : ℝ) (ys : ∀ i, y i < 1) :
    (∑ i, y i*((1-q)*((y i-q)/(1-y i)))) =
    (∑ i, (y i-q)^2/(1-y i)) + q*(∑ i, (y i-q)) := by
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : 0 < 1-y i := by linarith [ys i]
  field_simp
  ring

def comb (p : I → I → ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun a i := ∑ j, a j * p j i
  map_add' x y := by ext i; simp [add_mul,sum_add_distrib]
  map_smul' c x := by ext i; simp [mul_assoc,mul_sum]

theorem dual_bound (Y p : I → I → ℝ) (c : ℝ)
    (orth : ∀ j k, |(∑ i, Y j i*p k i)-(if j=k then 1 else 0)| ≤ c)
    (small : (Fintype.card I:ℝ)*c ≤ 1/2)
    (g : I → ℝ) (e b : ℝ) (bd : ∀ j i, |p j i| ≤ b)
    (test : ∀ j, |∑ i, Y j i*g i| ≤ e) (i : I) :
    |g i| ≤ Fintype.card I*(2*e*b) := by
  have estimate (a : I → ℝ) (f : ℝ)
      (hf : ∀ j, |∑ i, Y j i*comb p a i| ≤ f) (k : I) : |a k| ≤ 2*f := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun l => |a l|) univ_nonempty
    have err : |(∑ i, Y j i*comb p a i)-a j| ≤ |a j|/2 := by
      have eq : (∑ i, Y j i*comb p a i)-a j =
          ∑ l, a l*((∑ i, Y j i*p l i)-(if j=l then 1 else 0)) := by
        change (∑ i, Y j i*(∑ l, a l*p l i))-a j = _
        simp only [mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true,mul_sum]
        rw [sum_comm]
        congr 1
        exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
      rw [eq]
      apply (abs_sum_le_sum_abs _ _).trans
      apply (sum_le_sum (g:=fun _ => |a j| * c) (fun l hl => ?_)).trans
      · rw [sum_const,card_univ,nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_right small (abs_nonneg (a j))]
      · rw [abs_mul]
        exact mul_le_mul (hj l hl) (orth _ _) (abs_nonneg _) (abs_nonneg _)
    apply (hj k (mem_univ k)).trans
    linarith [abs_sub (a j) (∑ i, Y j i*comb p a i),abs_sub_comm (a j) (∑ i, Y j i*comb p a i),
      hf j,abs_add_le (a j - ∑ i, Y j i*comb p a i) (∑ i, Y j i*comb p a i),
      show |a j - (∑ i, Y j i*comb p a i) + (∑ i, Y j i*comb p a i)| = |a j| by rw [sub_add_cancel]]
  have inj : Function.Injective (comb p) := by
    intro a z h
    ext k
    have q := estimate (a-z) 0 (by simp [map_sub,h]) k
    simpa [sub_eq_zero] using (abs_nonpos_iff.mp (by simpa using q : |(a-z) k| ≤ 0))
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective inj g
  have ac := estimate a e (by rw [ha]; exact test)
  rw [← ha]
  change |∑ j, a j*p j i| ≤ _
  apply (abs_sum_le_sum_abs _ _).trans
  have h := sum_le_sum (s:=univ) fun j _ =>
    mul_le_mul (ac j) (bd j i) (abs_nonneg _) ((abs_nonneg _).trans (ac j))
  simpa [abs_mul] using h
#print axioms dual_bound

theorem bridge (a y m q : ℝ) (ap : 0 < a) (mp : 0 < m) :
    y*(a-m)^2/a = m^2*(y/a-q/m)-m*(y-q)+q*(a-m)+(y-q)*(a-m) := by
  field_simp
  ring

/- Local variance bound comparing an event of probability y with its
    superset of probability a. The quotient y/a is itself a short test. -/
omit [DecidableEq I] [Nonempty I] in
theorem comparison (a y : I → ℝ) (m q e c : ℝ) (mp : 0 < m) (mc : m ≤ 1)
    (qp : 0 ≤ q) (qc : q ≤ 1) (ep : 0 ≤ e) (cp : 0 < c)
    (ap : ∀ i, 0 < a i) (frac : ∀ i, c ≤ y i/a i)
    (first : |∑ i, (a i-m)| ≤ e)
    (second : |∑ i, (y i-q)| ≤ e)
    (ratio : |∑ i, (y i/a i-q/m)| ≤ e) :
    c^2*(∑ i, (a i-m)^2) ≤ 6*c*e+(∑ i, (y i-q)^2) := by
  have single (i) : c^2*(a i-m)^2 ≤
     2*c*(m^2*(y i/a i-q/m)-m*(y i-q)+q*(a i-m))+(y i-q)^2 := by
    have v := mul_le_mul_of_nonneg_right (frac i) (sq_nonneg (a i-m))
    rw [div_mul_eq_mul_div,bridge _ _ _ q (ap i) mp] at v
    linarith [mul_le_mul_of_nonneg_left v cp.le,sq_nonneg ((y i-q)-c*(a i-m))]
  have all := sum_le_sum (s:=univ) fun i _ => single i
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib,sum_sub_distrib,← mul_sum,
    ← mul_sum,← mul_sum] at all
  have b := mul_le_mul_of_nonneg_left (abs_le.mp ratio).2 (sq_nonneg m)
  have l := mul_le_mul_of_nonneg_left (abs_le.mp second).1 mp.le
  have r := mul_le_mul_of_nonneg_left (abs_le.mp first).2 qp
  apply all.trans
  have h : m^2*(∑ i, (y i/a i-q/m))-m*(∑ i, (y i-q))+q*(∑ i, (a i-m)) ≤ 3*e := by
    linarith [mul_le_mul_of_nonneg_right (show m^2 ≤ 1 by nlinarith) ep,
      mul_le_mul_of_nonneg_right mc ep,mul_le_mul_of_nonneg_right qc ep]
  linarith [mul_le_mul_of_nonneg_left h cp.le]

/-- Denominators near zero need no lower cutoff. -/
theorem ratio_bound (y q : ℝ) (ys : y < 1) :
    |(1-q)*((y-q)/(1-y))| ≤ |y-q|+(y-q)^2/(1-y) := by
  have z : 0 < 1-y := by linarith
  have eq : (1-q)*((y-q)/(1-y)) = y-q+(y-q)^2/(1-y) := by field_simp; ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) z.le)]
#print axioms comparison
#print axioms ratio_bound
end Menu
