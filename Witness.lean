import Pivot
noncomputable section
namespace Menu
open Finset

def second (z : ℝ) := 2*z^2/((1+z)*(1+2*z)*(1+3*z))

theorem curvature (z : ℝ) (hz : 0 ≤ z) :
    1/(1+z) - 2/(1+2*z) + 1/(1+3*z) = second z ∧
    0 ≤ second z ∧ second z ≤ 2*z^2 := by
  unfold second
  refine ⟨by field_simp; ring,by positivity,div_le_self (by positivity) ?_⟩
  nlinarith [sq_nonneg z,show 0 ≤ z^3 by positivity]

def strong (d z : ℝ) :=
  (1/2+d)/(1+z) + (1/2-2*d)/(1+2*z) + (1/2+d)/(1+3*z)

theorem both (d z : ℝ) (hz : 0 ≤ z) :
    strong d z - 3*(1/2)/(1+2*z) = (1/2+d)*second z := by
  unfold strong
  rw [← (curvature z hz).1]
  ring

theorem gain (d z : ℝ) (hd : 0 ≤ d) (hz : 0 ≤ z) (hu : z ≤ 1) :
    d*z^2/6 ≤ strong d z - strong (-d) z := by
  have h := both d z hz
  have k := both (-d) z hz
  have f : strong d z - strong (-d) z = 2*d*second z := by linarith
  rw [f]
  unfold second
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have m : (1+z)*(1+2*z)*(1+3*z) ≤ 2*3*(4:ℝ) := by gcongr <;> linarith
  linarith [mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ d*z^2)]

def oneMass (d z : ℝ) := z/(1/2+d+z)+2*z/(1/2-2*d+2*z)+3*z/(1/2+d+3*z)

lemma scalar (y w f : ℝ) (_hp : 0 < w) (hf : 1/4 ≤ w+f) (hy : 0 ≤ y) :
    0 ≤ w^2*(y/(w+f))-y*(w-f) ∧
    w^2*(y/(w+f))-y*(w-f) ≤ 4*y*f^2 := by
  have p : 0 < w+f := by linarith
  have eq : w^2*(y/(w+f))-y*(w-f) = y*f^2/(w+f) := by field_simp; ring
  rw [eq]
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ p]
  linarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ y*f^2 by positivity)]

/-- Only one of the two special items survives. Both signs of d are allowed. -/
theorem one (d z : ℝ) (hd : |d| ≤ 1/8) (hz : 0 ≤ z) (hu : z ≤ 1) :
    |oneMass d z - 3*(2*z)/(1/2+2*z)| ≤ 400*(z*d^2+z^2) := by
  let w : ℝ := 1/2+2*z
  have wp : 0 < w := by unfold w; positivity
  rw [abs_le] at hd
  have P := scalar z w (d-z) wp (by unfold w; linarith) hz
  have Q := scalar (2*z) w (-2*d) wp (by unfold w; linarith) (by positivity)
  have R := scalar (3*z) w (d+z) wp (by unfold w; linarith) (by positivity)
  rw [show w+(d-z) = 1/2+d+z by unfold w; ring] at P
  rw [show w+(-2*d) = 1/2-2*d+2*z by unfold w; ring] at Q
  rw [show w+(d+z) = 1/2+d+3*z by unfold w; ring] at R
  have f : w^2*(3*(2*z)/(1/2+2*z)) = 6*z*w := by
    change w^2*(3*(2*z)/w) = _
    field_simp
    ring
  have b : 1/4 ≤ w^2 := by unfold w; nlinarith
  have h := mul_le_mul_of_nonneg_right b (show 0 ≤ 400*(z*d^2+z^2) by positivity)
  have u := mul_nonneg hz (sq_nonneg (d-z))
  have v := mul_nonneg hz (sq_nonneg (d+z))
  have t := mul_le_mul_of_nonneg_right hu (sq_nonneg z)
  have a := mul_nonneg hz (sq_nonneg d)
  unfold oneMass
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (show 0 < w^2 by positivity) <;>
    linarith [P.1,P.2,Q.1,Q.2,R.1,R.2,sq_nonneg z]

theorem twoGain (d z : ℝ) (hd : 0 ≤ d) (hz : 0 ≤ z) (hu : z ≤ 1) :
    d*z/2 ≤ 2*d/(1+z)-2*d/(1+3*z) := by
  have h : (1+z)*(1+3*z) ≤ 8 := by nlinarith
  have e : 2*d/(1+z)-2*d/(1+3*z) = 4*d*z/((1+z)*(1+3*z)) := by
    field_simp
    ring
  rw [e,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ d*z)]
#print axioms both
#print axioms gain
#print axioms one
#print axioms twoGain

/-- With k=1 and m/M ≤ d² this checks the two nontrivial kinds
    of short tests in unaveraged units and the full-list gap.
    Neutral, identical extra heads do not change these sums. -/
theorem sharp (d : ℝ) (dp : 0 < d) (du : d ≤ 1/8) :
    (∀ z : ℝ, 0 ≤ z → z ≤ d^2 →
     (∀ a : ℝ, |a| ≤ d →
      |oneMass a z - 3*(2*z)/(1/2+2*z)| ≤ 800*d^4 ∧
      |strong a z - 3*(1/2)/(1+2*z)| ≤ 800*d^4) ∧
      |second z| ≤ 800*d^4) ∧
    d/6 ≤ strong d 1 - strong (-d) 1 := by
  refine ⟨?_,by simpa using gain d 1 dp.le (by norm_num) (by norm_num)⟩
  intro z hz hu
  have z2 : z^2 ≤ d^4 := by nlinarith [mul_le_mul_of_nonneg_right hu hz,
    mul_le_mul_of_nonneg_left hu (sq_nonneg d)]
  have b := curvature z hz
  have f : |second z| ≤ 800*d^4 := by rw [abs_of_nonneg b.2.1]; linarith [b.2.2,sq_nonneg z]
  refine ⟨?_,f⟩
  intro a ha
  constructor
  · apply (one a z (ha.trans du) hz (by nlinarith)).trans
    have a2 : a^2 ≤ d^2 := by nlinarith [sq_abs a,abs_nonneg a]
    linarith [mul_le_mul_of_nonneg_left a2 hz,mul_le_mul_of_nonneg_right hu (sq_nonneg d)]
  · rw [both a z hz,abs_mul]
    have ca : |1/2+a| ≤ 1 := by rw [abs_le] at ha ⊢; constructor <;> linarith
    exact (mul_le_of_le_one_left (abs_nonneg _) ca).trans f

/-- The third-order cancellation for three leaders and four heads.
    m is the number of included leaders, either 2 or 3. -/
theorem cubic_cancel (m u : ℝ) (hm : m = 2 ∨ m = 3) :
    (-7*m^2+35*m-42)*u^3 = 0 := by rcases hm with rfl|rfl <;> ring

theorem three_leader_slope :
    (3:ℝ)/(3+13/10)-2/(3+17/10)-1/(3+5/10) = -192/14147 := by norm_num

#print axioms sharp
#print axioms three_leader_slope
end Menu
