import MatchedBound

open scoped BigOperators
open Finset Metric

namespace LemniscateFourier

variable {n : ℕ}

private theorem square_product_pair (z w : Fin n → ℂ) :
    (∏ i, ‖∏ j, (w i - z j)‖) ^ 2 =
      ∏ i, ∏ j, (‖w i - z j‖ * ‖w j - z i‖) := by
  simp only [norm_prod, pow_two, Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_comm

private theorem matched_square_le (z w : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) {t : ℝ} (ht : 0 < t) (hw : ∀ i, ‖w i - z i‖ ≤ t) :
    (∏ i, ‖∏ j, (w i - z j)‖) ^ 2 ≤
      (t ^ 2 * ((1 + t) ^ 2) ^ (n - 1)) ^ n *
        offKernel (1 + t)⁻¹ z * offKernel (1 + t)⁻¹ (fun i => w i / ((1 + t : ℝ) : ℂ)) := by
  let A := 1 + t
  let a := A⁻¹
  let v := fun i => w i / (A : ℂ)
  let p := fun i j => ‖w i - z j‖ * ‖w j - z i‖
  let q := fun i j => A ^ 2 * ‖kernel a (z i) (z j)‖ * ‖kernel a (v i) (v j)‖
  let b := t ^ 2 * (A ^ 2) ^ (n - 1)
  have hcard (i : Fin n) : (univ.erase i).card = n - 1 := by simp
  have hrow (i : Fin n) :
      ∏ j, p i j ≤ b * (∏ j ∈ univ.erase i, ‖kernel a (z i) (z j)‖) *
        (∏ j ∈ univ.erase i, ‖kernel a (v i) (v j)‖) := by
    have hlt : ∏ j ∈ univ.erase i, p i j ≤ ∏ j ∈ univ.erase i, q i j :=
      prod_le_prod₀ (fun j _ => by dsimp [p]; positivity) (fun j _ =>
        paired_kernel ht (hz i) (hz j) (hw i) (hw j))
    rw [← prod_erase_mul _ _ (mem_univ i)]
    calc
      _ ≤ (∏ j ∈ univ.erase i, q i j) * (t ^ 2) := by
        apply mul_le_mul hlt _ (by dsimp [p]; positivity) (by dsimp [q]; positivity)
        rw [pow_two]
        exact mul_le_mul (hw i) (hw i) (norm_nonneg _) ht.le
      _ = _ := by
        simp only [q, b, Finset.prod_mul_distrib, Finset.prod_const, hcard]
        ring
  rw [square_product_pair]
  change (∏ i, ∏ j, p i j) ≤ b ^ n * offKernel a z * offKernel a v
  calc
    _ ≤ ∏ i, b * (∏ j ∈ univ.erase i, ‖kernel a (z i) (z j)‖) *
          (∏ j ∈ univ.erase i, ‖kernel a (v i) (v j)‖) :=
      prod_le_prod₀ (fun i _ => by dsimp [p]; positivity) (fun i _ => hrow i)
    _ = _ := by simp only [offKernel, Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]

private theorem inverse_pow_lower (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (hsmall : (n : ℝ) * t ≤ 1 / 32) :
    (1 : ℝ) / 2 ≤ ((1 + t)⁻¹) ^ (2 * n) := by
  have hA : 0 < 1 + t := by positivity
  have hinv : 1 - t ≤ (1 + t)⁻¹ := by
    rw [← one_div, le_div_iff₀ hA]
    nlinarith
  have hnat : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht1 : t ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hnat) ht.le]
  have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -t by linarith) (2 * n)
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1 - t by linarith) hinv (2 * n)
  have h := hbern.trans (by simpa only [sub_eq_add_neg] using hpow)
  push_cast at h
  nlinarith

private theorem bounded_product_lt_one (hn : 0 < n)
    (z w : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) {t : ℝ} (ht : 0 < t)
    (hw : ∀ i, ‖w i - z i‖ ≤ t) (hsmall : (n : ℝ) * t ≤ 1 / 32) :
    (∏ i, ‖∏ j, (w i - z j)‖) < 1 := by
  let A := 1 + t
  let a := A⁻¹
  let v := fun i => w i / (A : ℂ)
  let E := Real.exp (-(n : ℝ) / 8)
  have hA : 0 < A := by dsimp [A]; positivity
  have ha : 0 ≤ a := inv_nonneg.mpr hA.le
  have ha' : a < 1 := inv_lt_one_of_one_lt₀ (by dsimp [A]; linarith)
  have ha2 : (1 : ℝ) / 2 ≤ a ^ (2 * n) := inverse_pow_lower hn ht hsmall
  have hd (i : Fin n) : ‖v i‖ ≤ 1 := by
    have hbound : ‖w i‖ ≤ A := by dsimp [A]; linarith [norm_sub_norm_le (w i) (z i), hz i, hw i]
    change ‖w i / (A : ℂ)‖ ≤ 1
    rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA, div_le_iff₀ hA, one_mul]
  have hkz := offKernel_disk hn ha ha' ha2 z hz
  have hkv := offKernel_disk hn ha ha' ha2 v hd
  have hbound := matched_square_le z w hz ht hw
  change _ ≤ (t ^ 2 * (A ^ 2) ^ (n - 1)) ^ n * offKernel a z * offKernel a v at hbound
  have hfin : (∏ i, ‖∏ j, (w i - z j)‖) ^ 2 ≤ (A ^ n) ^ (2 * n) * E ^ 2 := by
    have hratio : (1 - a)⁻¹ = A / t := by
      dsimp [a, A]
      have h : 1 + t ≠ 0 := ne_of_gt hA
      field_simp [ne_of_gt ht]
      ring
    have hmul : t ^ 2 * (A ^ 2) ^ (n - 1) * (A / t) ^ 2 = (A ^ n) ^ 2 := by
      have hcancel : t ^ 2 * (A / t) ^ 2 = A ^ 2 := by
        rw [← mul_pow, mul_div_cancel₀ _ (ne_of_gt ht)]
      rw [mul_right_comm, hcancel, ← pow_succ', Nat.sub_add_cancel (by omega), ← pow_mul, mul_comm 2 n, pow_mul]
    calc
      _ ≤ (t ^ 2 * (A ^ 2) ^ (n - 1)) ^ n * ((1 - a)⁻¹ ^ n * E) *
          ((1 - a)⁻¹ ^ n * E) := by
        apply hbound.trans
        have hk (u : Fin n → ℂ) : 0 ≤ offKernel a u := by unfold offKernel; positivity
        have hb0 : 0 ≤ (t ^ 2 * (A ^ 2) ^ (n - 1)) ^ n := by positivity
        have hr0 : 0 ≤ (1 - a)⁻¹ ^ n * E := by dsimp [E]; positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hkz hb0) hkv (hk v) (mul_nonneg hb0 hr0)
      _ = _ := by
        rw [hratio]
        have he : (t ^ 2 * (A ^ 2) ^ (n - 1)) ^ n * ((A / t) ^ n * E) * ((A / t) ^ n * E) =
            (t ^ 2 * (A ^ 2) ^ (n - 1) * (A / t) ^ 2) ^ n * E ^ 2 := by
          simp only [mul_pow]
          rw [pow_right_comm (A / t) 2 n]
          ring
        rw [he, hmul, ← pow_mul]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : Real.log A ≤ t := by
    dsimp [A]
    linarith [Real.log_le_sub_one_of_pos hA]
  have hpow : A ^ n ≤ Real.exp (1 / 32) := by
    rw [← Real.exp_log hA, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hlog hnR.le).trans hsmall)
  have hlt : (A ^ n) ^ (2 * n) * E ^ 2 < 1 := by
    calc
      _ ≤ Real.exp (1 / 32) ^ (2 * n) * E ^ 2 := by gcongr
      _ = Real.exp (-(3 * (n : ℝ)) / 16) := by
        dsimp [E]
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact (sq_lt_sq₀ (by positivity) zero_le_one).mp (by simpa using hfin.trans_lt hlt)

theorem small_ball (hn : 0 < n) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ center : ℂ, Metric.ball center (1 / (32 * (n : ℝ))) ⊆
      {w : ℂ | ‖∏ i, (w - z i)‖ < 1} := by
  classical
  let t : ℝ := 1 / (32 * (n : ℝ))
  have ht : 0 < t := by dsimp [t]; positivity
  have hs : (n : ℝ) * t ≤ 1 / 32 := by
    dsimp [t]
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
    field_simp
    norm_num
  by_contra h
  have hw (i : Fin n) : ∃ w : ℂ, ‖w - z i‖ ≤ t ∧ 1 ≤ ‖∏ j, (w - z j)‖ := by
    have hno : ¬ Metric.ball (z i) t ⊆ {w : ℂ | ‖∏ j, (w - z j)‖ < 1} :=
      fun hsub => h ⟨z i, hsub⟩
    obtain ⟨w, hw, hp⟩ := Set.not_subset.mp hno
    exact ⟨w, (by simpa [Metric.mem_ball, dist_eq_norm] using
      (show dist w (z i) < t from hw).le), le_of_not_gt hp⟩
  choose w hwt hwp using hw
  exact (not_lt_of_ge (Finset.one_le_prod₀ fun i _ => hwp i))
    (bounded_product_lt_one hn z w hz ht hwt hs)

end LemniscateFourier
