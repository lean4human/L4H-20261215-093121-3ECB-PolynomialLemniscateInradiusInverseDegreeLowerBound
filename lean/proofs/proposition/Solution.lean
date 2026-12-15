import Target

open scoped BigOperators ComplexConjugate

/-
问题出处为 P. Erdős、F. Herzog、G. Piranian,
Metric properties of polynomials, J. Analyse Math. 6 (1958), 125–148,
印刷页 134，第三题第二问。根心圆盘与指数界的思路按简报归功于 Geng–Qiu 推论 2.4。
固定形式化参考为 Kitamura 的 Erdos1039.lean。
https://github.com/KitaKen1/erdos1039-lean/blob/9ae46727eef654665a51e8341961feb0127a2a44/Erdos1039.lean (lines 6205 to 6213)
https://github.com/KitaKen1/erdos1039-lean/blob/9ae46727eef654665a51e8341961feb0127a2a44/Erdos1039.lean (lines 6423 to 6445)
-/

/-- The logarithmic series expresses the negative logarithm of this product
as a sum of squared power sums with nonnegative weights. -/
private theorem erdos1039_kernel_product {n : ℕ} (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ < 1) : (∏ i, ∏ j, ‖1 - z i * conj (z j)‖) ≤ 1 := by
  let K (i j : Fin n) : ℝ := ‖1 - z i * conj (z j)‖
  change (∏ i, ∏ j, K i j) ≤ 1
  have hnorm (i j : Fin n) : ‖z i * conj (z j)‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left (hz j).le (norm_nonneg (z i))).trans_lt
      (by simpa only [mul_one] using hz i)
  have hk (i j : Fin n) : 0 < K i j := by
    apply norm_pos_iff.mpr
    intro he
    have heq : (1 : ℂ) - z i * conj (z j) = 0 := he
    have h := hnorm i j
    rw [← sub_eq_zero.mp heq, norm_one] at h
    exact (lt_irrefl 1) h
  have hseries (i j : Fin n) :
      HasSum (fun k : ℕ => (((z i * conj (z j)) ^ k) / (k : ℂ)).re)
        (-Real.log (K i j)) := by
    simpa only [K, Complex.neg_re, Complex.log_re] using
      Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log (hnorm i j))
  have hsum :
      HasSum (fun k : ℕ => ∑ i, ∑ j, (((z i * conj (z j)) ^ k) / (k : ℂ)).re)
        (∑ i, ∑ j, -Real.log (K i j)) :=
    hasSum_sum (fun i _ => hasSum_sum (fun j _ => hseries i j))
  have hre (f : Fin n → ℂ) : (∑ i, f i).re = ∑ i, (f i).re := by
    simpa only [Complex.reCLM_apply] using (map_sum Complex.reCLM f Finset.univ)
  have hterm (k : ℕ) :
      0 ≤ ∑ i, ∑ j, (((z i * conj (z j)) ^ k) / (k : ℂ)).re := by
    let u : ℂ := ∑ i, z i ^ k
    have heq : (∑ i, ∑ j, (z i * conj (z j)) ^ k / (k : ℂ)) =
        u * conj u / (k : ℂ) := by
      calc
        _ = (∑ i, ∑ j, z i ^ k * conj (z j ^ k)) / (k : ℂ) := by
          simp only [div_eq_mul_inv, Finset.sum_mul, mul_pow, map_pow]
        _ = _ := by
          simp only [u, map_sum, Fintype.sum_mul_sum]
    simp only [← hre]
    rw [heq, Complex.mul_conj, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.ofReal_re]
    exact div_nonneg (Complex.normSq_nonneg u) (Nat.cast_nonneg k)
  have hnonneg := tsum_nonneg (L := SummationFilter.unconditional ℕ) hterm
  rw [hsum.tsum_eq] at hnonneg
  have hlogs : (∑ i, ∑ j, Real.log (K i j)) ≤ 0 := by
    simp only [Finset.sum_neg_distrib] at hnonneg
    exact neg_nonneg.mp hnonneg
  have hrow (i : Fin n) : 0 < ∏ j, K i j := Finset.prod_pos fun j _ => hk i j
  have hlogprod : Real.log (∏ i, ∏ j, K i j) = ∑ i, ∑ j, Real.log (K i j) := by
    rw [Real.log_prod (fun i _ => (hrow i).ne')]
    exact Finset.sum_congr rfl fun i _ => Real.log_prod fun j _ => (hk i j).ne'
  have hp : 0 < ∏ i, ∏ j, K i j := Finset.prod_pos fun i _ => hrow i
  simpa only [Real.exp_zero] using (Real.log_le_iff_le_exp hp).mp (hlogprod.le.trans hlogs)

private theorem erdos1039_kernel_sq (x y : ℂ) :
    ‖1 - x * conj y‖ ^ 2 =
      ‖x - y‖ ^ 2 + (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Pair the two directed distances using the midpoint of each root and its
test point. On the diagonal the displacement uses at most half the bound. -/
private theorem erdos1039_displacement_product {n : ℕ} {r : ℝ} (hr : 0 < r)
    (a w : Fin n → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hw : ∀ i, ‖w i - a i‖ ≤ r) :
    (∏ i, ∏ j, ‖w i - a j‖) ≤ ((1 / 2 : ℝ) * (1 + 3 * r) ^ n) ^ n := by
  classical
  let R : ℝ := 1 + 3 * r
  have hR : 0 < R := by dsimp [R]; positivity
  let m (i : Fin n) : ℂ := (w i + a i) / 2
  let d (i : Fin n) : ℂ := (w i - a i) / 2
  let z (i : Fin n) : ℂ := m i / (R : ℂ)
  let K (i j : Fin n) : ℝ := ‖1 - z i * conj (z j)‖
  let A (i j : Fin n) : ℝ := ‖w i - a j‖
  let B (i j : Fin n) : ℝ := (if j = i then (1 / 2 : ℝ) else 1) * (R * K i j)
  have hm (i : Fin n) : (R : ℂ) * z i = m i := by
    dsimp only [z]
    exact mul_div_cancel₀ (m i) (Complex.ofReal_ne_zero.mpr hR.ne')
  have hd (i : Fin n) : ‖d i‖ ≤ r / 2 := by
    change ‖(w i - a i) / (2 : ℂ)‖ ≤ r / 2
    rw [norm_div, Complex.norm_two]
    exact div_le_div_of_nonneg_right (hw i) (by norm_num)
  have hmnorm (i : Fin n) : R * ‖z i‖ ≤ 1 + r := by
    rw [← Complex.norm_of_nonneg hR.le, ← norm_mul, hm]
    have he : m i = a i + d i := by
      dsimp only [m, d]
      ring
    rw [he]
    exact (norm_add_le _ _).trans (by linarith only [ha i, hd i, hr])
  have hz (i : Fin n) : ‖z i‖ < 1 := by
    have h : R * ‖z i‖ < R * 1 := by
      rw [mul_one]
      exact (hmnorm i).trans_lt (by dsimp only [R]; linarith)
    exact lt_of_mul_lt_mul_left h hR.le
  have hslack (i : Fin n) : 2 * r ≤ R * (1 - ‖z i‖ ^ 2) := by
    have h := mul_nonneg hR.le
      (mul_nonneg (norm_nonneg (z i)) (sub_nonneg.mpr (hz i).le))
    calc
      2 * r = R - (1 + r) := by dsimp only [R]; ring
      _ ≤ R - R * ‖z i‖ := sub_le_sub_left (hmnorm i) _
      _ ≤ _ := by nlinarith only [h]
  have hpair (i j : Fin n) : A i j * A j i ≤ (B i j) ^ 2 := by
    by_cases hij : j = i
    · subst j
      have hnn : 0 ≤ 1 - ‖z i‖ ^ 2 := sub_nonneg.mpr
        (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hz i).le 2)
      have hdiag : K i i = 1 - ‖z i‖ ^ 2 := by
        dsimp only [K]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.norm_of_nonneg hnn]
      have hle : A i i ≤ B i i := by
        change ‖w i - a i‖ ≤ (if i = i then (1 / 2 : ℝ) else 1) * (R * K i i)
        rw [if_pos (show i = i from rfl), hdiag]
        calc
          ‖w i - a i‖ ≤ r := hw i
          _ = (1 / 2 : ℝ) * (2 * r) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hslack i) (by norm_num)
      simpa only [pow_two] using pow_le_pow_left₀ (norm_nonneg (w i - a i)) hle 2
    · simp only [B, if_neg hij, one_mul]
      have hds : ‖d i + d j‖ ≤ r := (norm_add_le _ _).trans (by linarith [hd i, hd j])
      have hdiff : ‖m i - m j‖ = R * ‖z i - z j‖ := by
        rw [← hm i, ← hm j, ← mul_sub, norm_mul, Complex.norm_of_nonneg hR.le]
      have hgap : (2 * r) * (2 * r) ≤
          (R * (1 - ‖z i‖ ^ 2)) * (R * (1 - ‖z j‖ ^ 2)) :=
        mul_le_mul (hslack i) (hslack j) (by positivity)
          ((show 0 ≤ 2 * r by positivity).trans (hslack i))
      calc
        A i j * A j i = ‖(d i + d j) ^ 2 - (m i - m j) ^ 2‖ := by
          dsimp only [A]
          rw [← norm_mul]
          congr 1
          dsimp only [d, m]
          ring
        _ ≤ ‖d i + d j‖ ^ 2 + ‖m i - m j‖ ^ 2 := by
          simpa only [pow_two, norm_mul] using
            norm_sub_le ((d i + d j) ^ (2 : ℕ)) ((m i - m j) ^ (2 : ℕ))
        _ ≤ r ^ 2 + ‖m i - m j‖ ^ 2 :=
          add_le_add (pow_le_pow_left₀ (norm_nonneg _) hds 2) le_rfl
        _ ≤ (R * K i j) ^ 2 := by
          simp only [hdiff, mul_pow, show K i j ^ 2 = _ from erdos1039_kernel_sq (z i) (z j)]
          nlinarith only [hgap, sq_nonneg r]
  have hprod : (∏ i, ∏ j, A i j) ≤ ∏ i, ∏ j, B i j := by
    have hswap : (∏ i, ∏ j, A j i) = ∏ i, ∏ j, A i j := Finset.prod_comm
    have hsq : (∏ i, ∏ j, A i j * A j i) ≤ ∏ i, ∏ j, (B i j) ^ 2 :=
      Finset.prod_le_prod₀
        (fun i _ => Finset.prod_nonneg fun j _ =>
          mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (fun i _ => Finset.prod_le_prod₀
          (fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun j _ => hpair i j))
    have hb (i j : Fin n) : 0 ≤ B i j := by
      dsimp only [B, K]
      split <;> positivity
    apply (sq_le_sq₀
      (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => norm_nonneg (w i - a j))
      (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => hb i j)).mp
    simpa only [pow_two, Finset.prod_mul_distrib, hswap] using hsq
  have hB : (∏ i, ∏ j, B i j) =
      ((1 / 2 : ℝ) * R ^ n) ^ n * (∏ i, ∏ j, K i j) := by
    have hrow (i : Fin n) :
        (∏ j, B i j) = ((1 / 2 : ℝ) * R ^ n) * (∏ j, K i j) := by
      dsimp only [B]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      rw [Fintype.prod_ite_eq' i (fun _ => (1 / 2 : ℝ))]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
    simp only [hrow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, mul_pow]
  change (∏ i, ∏ j, A i j) ≤ ((1 / 2 : ℝ) * R ^ n) ^ n
  exact hprod.trans (hB.le.trans (mul_le_of_le_one_right (by positivity)
    (erdos1039_kernel_product z hz)))

private theorem erdos1039_root_ball {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∃ i : Fin n, Metric.ball (a i) (1 / (12 * (n : ℝ))) ⊆
      {w : ℂ | ‖∏ j : Fin n, (w - a j)‖ < 1} := by
  classical
  let r : ℝ := 1 / (12 * (n : ℝ))
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : 0 < r := by dsimp only [r]; positivity
  by_contra h
  have hbad (i : Fin n) : ∃ w : ℂ, ‖w - a i‖ ≤ r ∧ 1 ≤ ‖∏ j, (w - a j)‖ := by
    have hsub : ¬ Metric.ball (a i) r ⊆ {w : ℂ | ‖∏ j : Fin n, (w - a j)‖ < 1} :=
      fun hi => h ⟨i, hi⟩
    obtain ⟨w, hw, hnot⟩ := Set.not_subset.mp hsub
    exact ⟨w, (by simpa only [Metric.mem_ball, dist_eq_norm] using hw :
      ‖w - a i‖ < r).le, le_of_not_gt hnot⟩
  choose w hw hlarge using hbad
  have hlargeProd : 1 ≤ ∏ i, ∏ j, ‖w i - a j‖ := by
    refine Finset.one_le_prod₀ fun i _ => ?_
    simpa only [norm_prod] using hlarge i
  have hnr : (n : ℝ) * (3 * r) = 1 / 4 := by
    dsimp only [r]
    field_simp [hnR.ne'] <;> ring
  have hpow : (1 + 3 * r) ^ n < 2 :=
    calc
      (1 + 3 * r) ^ n ≤ (Real.exp (3 * r)) ^ n := by
        apply pow_le_pow_left₀ (by positivity) _ n
        simpa only [add_comm] using Real.add_one_le_exp (3 * r)
      _ = Real.exp (1 / 4) := by rw [← Real.exp_nat_mul, hnr]
      _ < 1 / (1 - (1 / 4 : ℝ)) :=
        Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
      _ < 2 := by norm_num
  have hfinal : ((1 / 2 : ℝ) * (1 + 3 * r) ^ n) ^ n < 1 :=
    pow_lt_one₀ (by positivity) (by linarith only [hpow]) hn.ne'
  exact (not_lt_of_ge hlargeProd) ((erdos1039_displacement_product hr a w ha hw).trans_lt hfinal)

private theorem erdos1039_radii_nonempty {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ) :
    {r : ℝ | 0 < r ∧ ∃ c : ℂ,
      Metric.ball c r ⊆ {w : ℂ | ‖∏ j : Fin n, (w - a j)‖ < 1}}.Nonempty := by
  let i : Fin n := ⟨0, hn⟩
  have hc : Continuous (fun w : ℂ => ‖∏ j : Fin n, (w - a j)‖) :=
    (continuous_finsetProd (f := fun j (w : ℂ) => w - a j) Finset.univ
      fun _ _ => continuous_id.sub continuous_const).norm
  have hzero : (∏ j : Fin n, (a i - a j)) = 0 :=
    Finset.prod_eq_zero (f := fun j => a i - a j) (Finset.mem_univ i) (sub_self (a i))
  have hi : a i ∈ {w : ℂ | ‖∏ j : Fin n, (w - a j)‖ < 1} := by
    simp only [Set.mem_setOf_eq, hzero, norm_zero, zero_lt_one]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hc continuous_const) (a i) hi
  exact ⟨r, hr, a i, hball⟩

private theorem erdos1039_radii_bounded {n : ℕ} (a : Fin n → ℂ) :
    BddAbove {r : ℝ | 0 < r ∧ ∃ c : ℂ,
      Metric.ball c r ⊆ {w : ℂ | ‖∏ j : Fin n, (w - a j)‖ < 1}} := by
  let L : ℝ := 1 + ∑ j : Fin n, ‖a j‖
  have hL : 0 < L := by dsimp only [L]; positivity
  have hsub {w : ℂ} (hw : w ∈ {v : ℂ | ‖∏ j : Fin n, (v - a j)‖ < 1}) : ‖w‖ < L := by
    by_contra! h
    have hf (i : Fin n) : 1 ≤ ‖w - a i‖ := by
      have hs : ‖a i‖ ≤ ∑ j : Fin n, ‖a j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (a j)) (Finset.mem_univ i)
      have ht : ‖w‖ ≤ ‖w - a i‖ + ‖a i‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w - a i) (a i)
      dsimp only [L] at h
      linarith
    have hp : 1 ≤ ‖∏ j : Fin n, (w - a j)‖ := by
      rw [norm_prod]
      exact Finset.one_le_prod₀ fun i _ => hf i
    exact (not_lt_of_ge hp) hw
  refine ⟨2 * L, ?_⟩
  rintro r ⟨hr, c, hball⟩
  change r ≤ 2 * L
  by_contra! hlarge
  have hc : ‖c‖ < L := hsub (hball (Metric.mem_ball_self hr))
  have hnorm : ‖(L : ℂ)‖ = L := Complex.norm_of_nonneg hL.le
  have hmem : (L : ℂ) ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_sub_le (L : ℂ) c).trans_lt (by rw [hnorm]; linarith)
  have h := hsub (hball hmem)
  rw [hnorm] at h
  exact (lt_irrefl L) h

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨1 / 24, by norm_num, ?_⟩
  intro n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : 0 < 1 / (12 * (n : ℝ)) := by positivity
  have hall (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) :
      1 / (12 * (n : ℝ)) ≤ erdos1039Inradius a := by
    obtain ⟨i, hi⟩ := erdos1039_root_ball hn a ha
    unfold erdos1039Inradius
    exact (isLUB_csSup (erdos1039_radii_nonempty hn a) (erdos1039_radii_bounded a)).1
      ⟨hr, a i, hi⟩
  have hne : {r : ℝ | ∃ roots : Fin n → ℂ,
      (∀ i, ‖roots i‖ ≤ 1) ∧ r = erdos1039Inradius roots}.Nonempty := by
    let a : Fin n → ℂ := fun _ => 0
    exact ⟨erdos1039Inradius a, a, fun _ => by simp [a], rfl⟩
  have hbound : 1 / (12 * (n : ℝ)) ≤ erdos1039GuaranteedInradius n := by
    unfold erdos1039GuaranteedInradius
    refine le_csInf hne ?_
    rintro _ ⟨a, ha, rfl⟩
    exact hall a ha
  refine lt_of_lt_of_le ?_ hbound
  calc
    (1 / 24 : ℝ) / (n : ℝ) < (1 / 12 : ℝ) / (n : ℝ) :=
      div_lt_div_of_pos_right (by norm_num) hnR
    _ = 1 / (12 * (n : ℝ)) := by field_simp [hnR.ne'] <;> ring
