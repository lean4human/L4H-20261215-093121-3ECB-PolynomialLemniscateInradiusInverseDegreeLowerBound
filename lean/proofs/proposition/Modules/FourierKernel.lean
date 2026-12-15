import FejerBound

open scoped BigOperators ComplexConjugate
open Finset

namespace LemniscateFourier

variable {n : ℕ}

def kernel (a : ℝ) (z w : ℂ) : ℂ := 1 - (a : ℂ) * z * conj w

private theorem scaled_norm_lt_one {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖(a : ℂ) * z * conj w‖ < 1 := by
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  calc
    _ ≤ a * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz ha) hw (norm_nonneg _) (mul_nonneg ha zero_le_one)
    _ = a := by ring
    _ < 1 := ha'

private theorem kernel_ne_zero {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : kernel a z w ≠ 0 := by
  intro he
  have he' := sub_eq_zero.mp he
  have ht := scaled_norm_lt_one ha ha' hz hw
  rw [← he', norm_one] at ht
  exact (lt_irrefl (1 : ℝ)) ht

private theorem sum_scaled_powers (a : ℝ) (u : Fin n → ℂ) (k : ℕ) :
    (∑ i, ∑ j, ((a : ℂ) * u i * conj (u j)) ^ k / (k : ℂ)) =
      ((a : ℂ) ^ k / (k : ℂ)) * (moment u k * conj (moment u k)) := by
  rw [moment, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_pow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_pow, div_eq_mul_inv]
  ring

private theorem kernel_series {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) :
    HasSum (fun k : ℕ => a ^ (k + 1) / ((k : ℝ) + 1) * ‖moment u (k + 1)‖ ^ 2)
      (-∑ i, ∑ j, Real.log ‖kernel a (u i) (u j)‖) := by
  have h (i j : Fin n) := Complex.hasSum_taylorSeries_neg_log'
    (scaled_norm_lt_one ha ha' (hu i) (hu j))
  have hsum := hasSum_sum (s := (univ : Finset (Fin n)))
    (fun i _ => hasSum_sum (s := (univ : Finset (Fin n))) (fun j _ => h i j))
  have hreal := Complex.reCLM.hasSum hsum
  convert hreal using 1
  · ext k
    change _ = Complex.reLm (∑ i, ∑ j,
      ((a : ℂ) * u i * conj (u j)) ^ (k + 1) / ((k : ℂ) + 1))
    simp_rw [← Nat.cast_succ (R := ℂ), sum_scaled_powers,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have he : ((a ^ (k + 1) / ((k : ℝ) + 1) * ‖moment u (k + 1)‖ ^ 2 : ℝ) : ℂ) =
        (a : ℂ) ^ (k + 1) / ((k : ℂ) + 1) * (‖moment u (k + 1)‖ : ℂ) ^ 2 := by
      push_cast
      rfl
    rw [Nat.cast_succ, Complex.ofReal_pow, ← he]
    rfl
  · change _ = Complex.reLm (∑ i, ∑ j, -Complex.log (kernel a (u i) (u j)))
    simp only [map_sum, map_neg, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact (Complex.log_re _).symm

private theorem weight_lower {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    {k : ℕ} (hk : k ∈ range (2 * n)) :
    a ^ (2 * n) / (2 * (n : ℝ)) ≤ a ^ (k + 1) / ((k : ℝ) + 1) := by
  have hkn : k + 1 ≤ 2 * n := by have := mem_range.mp hk; omega
  have hle : (k : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast hkn
  exact div_le_div₀ (pow_nonneg ha _) (pow_le_pow_of_le_one ha ha' hkn) (by positivity) hle

private theorem log_kernel_le (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (ha2 : (1 : ℝ) / 2 ≤ a ^ (2 * n)) (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    ∑ i, ∑ j, Real.log ‖kernel a (u i) (u j)‖ ≤ -(n : ℝ) / 8 := by
  let term := fun k : ℕ => a ^ (k + 1) / ((k : ℝ) + 1) * ‖moment u (k + 1)‖ ^ 2
  have hnonneg (k : ℕ) : 0 ≤ term k := by dsimp [term]; positivity
  have hs := kernel_series ha ha' u (fun i => (hu i).le)
  have htrunc : ∑ k ∈ range (2 * n), term k ≤
      -∑ i, ∑ j, Real.log ‖kernel a (u i) (u j)‖ := by
    change HasSum term _ at hs
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum (range (2 * n)) (fun k _ => hnonneg k)
  have hw : (1 : ℝ) / (4 * n) ≤ a ^ (2 * n) / (2 * (n : ℝ)) := by
    calc
      _ = (1 / 2) / (2 * (n : ℝ)) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right ha2 (by positivity)
  have hmoment := moment_lower_bound hn u hu
  have hlow : (n : ℝ) / 8 ≤ ∑ k ∈ range (2 * n), term k := by
    calc
      _ = (1 / (4 * (n : ℝ))) * ((n : ℝ) ^ 2 / 2) := by
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
        field_simp
        ring
      _ ≤ (1 / (4 * (n : ℝ))) * ∑ k ∈ range (2 * n), ‖moment u (k + 1)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hmoment (by positivity)
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
          (hw.trans (weight_lower ha ha'.le hk)) (sq_nonneg _)
  linarith [hlow.trans htrunc]

noncomputable def offKernel (a : ℝ) (u : Fin n → ℂ) : ℝ :=
  ∏ i, ∏ j ∈ univ.erase i, ‖kernel a (u i) (u j)‖

theorem offKernel_boundary (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (ha2 : (1 : ℝ) / 2 ≤ a ^ (2 * n)) (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    offKernel a u ≤ (1 - a)⁻¹ ^ n * Real.exp (-(n : ℝ) / 8) := by
  have hpos : ∀ i j, 0 < ‖kernel a (u i) (u j)‖ := fun i j =>
    norm_pos_iff.mpr (kernel_ne_zero ha ha' (hu i).le (hu j).le)
  have hprodpos : 0 < ∏ i, ∏ j, ‖kernel a (u i) (u j)‖ :=
    prod_pos fun i _ => prod_pos fun j _ => hpos i j
  have hl := log_kernel_le hn ha ha' ha2 u hu
  have hb : (∏ i, ∏ j, ‖kernel a (u i) (u j)‖) ≤ Real.exp (-(n : ℝ) / 8) := by
    rw [← Real.exp_log hprodpos, Real.exp_le_exp]
    rw [Real.log_prod (fun i _ => ne_of_gt (prod_pos fun j _ => hpos i j))]
    simp_rw [Real.log_prod (fun j _ => ne_of_gt (hpos _ j))]
    exact hl
  have hdiag (i : Fin n) : ‖kernel a (u i) (u i)‖ = 1 - a := by
    rw [kernel, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu,
      one_pow, Complex.ofReal_one, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ha')]
  have hsplit : (∏ i, ∏ j, ‖kernel a (u i) (u j)‖) = offKernel a u * (1 - a) ^ n := by
    unfold offKernel
    have hc : (∏ _i : Fin n, (1 - a)) = (1 - a) ^ n := by simp
    rw [← hc, ← Finset.prod_mul_distrib]
    exact prod_congr rfl fun i _ => by
      rw [← hdiag i, Finset.prod_erase_mul _ _ (mem_univ i)]
  rw [hsplit] at hb
  rw [inv_pow, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (sub_pos.mpr ha') n)]
  exact hb

end LemniscateFourier
