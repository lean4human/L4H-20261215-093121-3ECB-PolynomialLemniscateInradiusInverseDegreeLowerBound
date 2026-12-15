import Mathlib

open scoped BigOperators ComplexConjugate

namespace LemniscateFourier

variable {n : ℕ}

/-- The difference between two nonnegative exponents, taken in either order. -/
private def gap (l m : ℕ) : ℕ := max (l - m) (m - l)

private theorem gap_comm (l m : ℕ) : gap l m = gap m l := by
  simp only [gap, max_comm]

private theorem gap_of_ge {l m : ℕ} (h : m ≤ l) : gap l m = l - m := by
  simp [gap, Nat.sub_eq_zero_of_le h]

private theorem sum_gap_column (f : ℕ → ℝ) (m : ℕ) :
    ∑ l ∈ Finset.range m, f (gap l m) = ∑ k ∈ Finset.range m, f (k + 1) := by
  refine Finset.sum_bij (fun l _ => m - l - 1) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_range] at hl ⊢
    omega
  · intro l hl q hq he
    simp only [Finset.mem_range] at hl hq
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    exact ⟨m - k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro l hl
    rw [gap_comm, gap_of_ge (Finset.mem_range.mp hl).le]
    congr 1
    have := Finset.mem_range.mp hl
    omega

private theorem double_sum_gap_le (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (m : ℕ) :
    ∑ l ∈ Finset.range m, ∑ r ∈ Finset.range m, f (gap l r) ≤
      m * f 0 + 2 * m * ∑ k ∈ Finset.range m, f (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun r => f (gap m r))]
    simp_rw [Finset.sum_range_succ (f := fun r => f (gap _ r))]
    rw [Finset.sum_add_distrib]
    have hcol := sum_gap_column f m
    rw [hcol, show (∑ r ∈ Finset.range m, f (gap m r)) =
      ∑ k ∈ Finset.range m, f (k + 1) by
        simpa only [gap_comm m] using hcol]
    rw [show gap m m = 0 by simp [gap]]
    push_cast
    rw [Finset.sum_range_succ]
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    have hnew : 0 ≤ f (m + 1) := hf _
    nlinarith [mul_nonneg hm hnew]

def moment (u : Fin n → ℂ) (k : ℕ) : ℂ := ∑ i, u i ^ k

theorem re_mul_conj (z : ℂ) : (z * conj z).re = ‖z‖ ^ 2 := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem pow_mul_conj_pow {z : ℂ} (hz : ‖z‖ = 1) {l r : ℕ} (h : r ≤ l) :
    z ^ l * conj (z ^ r) = z ^ (l - r) := by
  calc
    _ = (z ^ (l - r) * z ^ r) * conj (z ^ r) := by rw [← pow_add, Nat.sub_add_cancel h]
    _ = _ := by
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz,
        one_pow, one_pow, Complex.ofReal_one, mul_one]

private theorem mixed_moment (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ = 1) (l r : ℕ) :
    ‖∑ i, u i ^ l * conj (u i ^ r)‖ ^ 2 = ‖moment u (gap l r)‖ ^ 2 := by
  rcases le_total r l with h | h
  · simp only [moment, gap_of_ge h, pow_mul_conj_pow (hu _) h]
  · rw [gap_comm l r, gap_of_ge h]
    have he : (∑ i, u i ^ l * conj (u i ^ r)) = conj (moment u (r - l)) := by
      rw [moment, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← pow_mul_conj_pow (hu i) h, map_mul]
      change u i ^ l * star (u i ^ r) = star (u i ^ r) * star (star (u i ^ l))
      rw [star_star, mul_comm]
    rw [he, Complex.norm_conj]

private theorem norm_sum_square {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ l ∈ s, f l‖ ^ 2 = ∑ l ∈ s, ∑ r ∈ s, (f l * conj (f r)).re := by
  rw [← re_mul_conj, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  change Complex.reLm (∑ l ∈ s, ∑ r ∈ s, f l * conj (f r)) = _
  simp only [map_sum]
  rfl

private theorem mixed_sum_identity (u : Fin n → ℂ) (s : Finset ℕ) :
    ∑ i, ∑ j, ‖∑ l ∈ s, (u i * conj (u j)) ^ l‖ ^ 2 =
      ∑ l ∈ s, ∑ r ∈ s, ‖∑ i, u i ^ l * conj (u i ^ r)‖ ^ 2 := by
  let term (p : Fin n × Fin n) (q : ℕ × ℕ) :=
    ((u p.1 * conj (u p.2)) ^ q.1 * conj ((u p.1 * conj (u p.2)) ^ q.2)).re
  calc
    _ = ∑ p : Fin n × Fin n, ∑ q ∈ s ×ˢ s, term p q := by
      simp only [Fintype.sum_prod_type, Finset.sum_product, norm_sum_square, term]
    _ = ∑ q ∈ s ×ˢ s, ∑ p : Fin n × Fin n, term p q := Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type, norm_sum_square]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term]
      congr 1
      simp only [mul_pow, map_mul, map_pow]
      change u i ^ l * star (u j) ^ l * (star (u i) ^ r * star (star (u j)) ^ r) =
        u i ^ l * star (u i) ^ r * (star (u j) ^ l * star (star (u j)) ^ r)
      ring

theorem moment_lower_bound (hn : 0 < n) (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    (n : ℝ) ^ 2 / 2 ≤ ∑ k ∈ Finset.range (2 * n), ‖moment u (k + 1)‖ ^ 2 := by
  let m := 2 * n
  have hlo : (n : ℝ) * (m : ℝ) ^ 2 ≤
      ∑ i, ∑ j, ‖∑ l ∈ Finset.range m, (u i * conj (u j)) ^ l‖ ^ 2 := by
    have hd (i : Fin n) :
        ‖∑ l ∈ Finset.range m, (u i * conj (u i)) ^ l‖ ^ 2 = (m : ℝ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
      simp
    calc
      _ = ∑ _i : Fin n, (m : ℝ) ^ 2 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [← hd i]
        exact Finset.single_le_sum (f := fun j : Fin n =>
          ‖∑ l ∈ Finset.range m, (u i * conj (u j)) ^ l‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [mixed_sum_identity] at hlo
  simp_rw [mixed_moment u hu] at hlo
  have hhi := double_sum_gap_le (fun k => ‖moment u k‖ ^ 2) (fun _ => sq_nonneg _) m
  have hzero : ‖moment u 0‖ ^ 2 = (n : ℝ) ^ 2 := by simp [moment]
  rw [hzero] at hhi
  have h := hlo.trans hhi
  dsimp [m] at h ⊢
  push_cast at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra! hl
  nlinarith [mul_pos hn' (sub_pos.mpr hl)]

end LemniscateFourier
