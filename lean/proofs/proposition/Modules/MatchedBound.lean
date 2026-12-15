import DiskKernel

open scoped BigOperators ComplexConjugate
open Finset

namespace LemniscateFourier

variable {n : ℕ}

private theorem kernel_gap_sq {t : ℝ} (ht : 0 < t) {z w : ℂ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖z - w‖ ^ 2 + t ^ 2 / (1 + t) ≤
      (1 + t) * ‖kernel (1 + t)⁻¹ z w‖ ^ 2 := by
  let A := 1 + t
  have hA : 0 < A := by dsimp [A]; positivity
  have hd (q : ℂ) (hq : ‖q‖ ≤ 1) : 0 ≤ 1 - Complex.normSq q := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg q]
  have he : A * Complex.normSq (kernel A⁻¹ z w) - (Complex.normSq (z - w) + t ^ 2 / A) =
      (1 - A⁻¹) * ((1 - Complex.normSq z) + (1 - Complex.normSq w)) +
      A⁻¹ * (1 - Complex.normSq z) * (1 - Complex.normSq w) := by
    have hAne : 1 + t ≠ 0 := ne_of_gt hA
    simp only [A, kernel, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    field_simp
    ring
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  change _ + t ^ 2 / A ≤ A * Complex.normSq (kernel A⁻¹ z w)
  have hainv : 0 ≤ 1 - A⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by dsimp [A]; linarith))
  have hright := add_nonneg (mul_nonneg hainv (add_nonneg (hd z hz) (hd w hw)))
    (mul_nonneg (mul_nonneg (inv_nonneg.mpr hA.le) (hd z hz)) (hd w hw))
  linarith [he]

theorem paired_kernel {t : ℝ} (ht : 0 < t) {x y u v : ℂ}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hu : ‖u - x‖ ≤ t) (hv : ‖v - y‖ ≤ t) :
    ‖u - y‖ * ‖v - x‖ ≤
      (1 + t) ^ 2 * ‖kernel (1 + t)⁻¹ x y‖ *
        ‖kernel (1 + t)⁻¹ (u / ((1 + t : ℝ) : ℂ)) (v / ((1 + t : ℝ) : ℂ))‖ := by
  let A := 1 + t
  have hA : 0 < A := by dsimp [A]; positivity
  have huc : ‖u‖ ≤ A := by dsimp [A]; linarith [norm_sub_norm_le u x]
  have hvc : ‖v‖ ≤ A := by dsimp [A]; linarith [norm_sub_norm_le v y]
  have hnormA : ‖(A : ℂ)‖ = A := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  have huw : ‖u / (A : ℂ)‖ ≤ 1 := by rw [norm_div, hnormA, div_le_iff₀ hA, one_mul]; exact huc
  have hvw : ‖v / (A : ℂ)‖ ≤ 1 := by rw [norm_div, hnormA, div_le_iff₀ hA, one_mul]; exact hvc
  have hpair : ‖u - y‖ * ‖v - x‖ ≤ ‖x - y‖ * ‖u - v‖ + t ^ 2 := by
    have hidentity : (u - y) * (v - x) = (u - x) * (v - y) - (x - y) * (u - v) := by ring
    rw [← norm_mul, hidentity]
    calc
      _ ≤ ‖(u - x) * (v - y)‖ + ‖(x - y) * (u - v)‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul, norm_mul, sq, add_comm]
        exact add_le_add_right (mul_le_mul hu hv (norm_nonneg _) ht.le) _
  let X := ‖x - y‖
  let Y := ‖u - v‖
  let p := ‖kernel A⁻¹ x y‖
  let q := ‖kernel A⁻¹ (u / (A : ℂ)) (v / (A : ℂ))‖
  have hreal : (X * Y + t ^ 2) ^ 2 ≤ (X ^ 2 + t ^ 2 / A) * (Y ^ 2 + t ^ 2 * A) := by
    rw [← sub_nonneg]
    have he : (X ^ 2 + t ^ 2 / A) * (Y ^ 2 + t ^ 2 * A) - (X * Y + t ^ 2) ^ 2 =
        (t ^ 2 / A) * (A * X - Y) ^ 2 := by field_simp; ring
    rw [he]
    positivity
  have hX : X ^ 2 + t ^ 2 / A ≤ A * p ^ 2 := kernel_gap_sq ht hx hy
  have hY : Y ^ 2 + t ^ 2 * A ≤ A ^ 3 * q ^ 2 := by
    have hb := kernel_gap_sq ht huw hvw
    change ‖u / (A : ℂ) - v / (A : ℂ)‖ ^ 2 + t ^ 2 / A ≤ A * q ^ 2 at hb
    rw [← sub_div, norm_div, hnormA, ← show Y = ‖u - v‖ by rfl, div_pow] at hb
    have hb' := mul_le_mul_of_nonneg_left hb (sq_nonneg A)
    have he : A ^ 2 * (Y ^ 2 / A ^ 2 + t ^ 2 / A) = Y ^ 2 + t ^ 2 * A := by field_simp
    rw [he] at hb'
    nlinarith
  have hsquares : (X * Y + t ^ 2) ^ 2 ≤ (A ^ 2 * p * q) ^ 2 := by
    calc
      _ ≤ _ := hreal
      _ ≤ (A * p ^ 2) * (A ^ 3 * q ^ 2) := by gcongr
      _ = _ := by ring
  exact hpair.trans (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsquares)

end LemniscateFourier
