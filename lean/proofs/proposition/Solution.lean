import Target
import SmallDisk

open scoped BigOperators

theorem erdos1039_lemniscate_subset {n : ℕ} {roots : Fin n → ℂ}
    (hz : ∀ i, ‖roots i‖ ≤ 1) :
    {w : ℂ | ‖∏ i : Fin n, (w - roots i)‖ < 1} ⊆ Metric.ball 0 2 := by
  intro w hw
  by_contra! hnorm
  have hdist : 2 ≤ ‖w‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hnorm
  have hall : ∀ i : Fin n, 1 ≤ ‖w - roots i‖ := by
    intro i
    linarith [norm_sub_norm_le w (roots i), hz i]
  have hp : 1 ≤ ‖∏ i : Fin n, (w - roots i)‖ := by
    rw [norm_prod]
    exact Finset.one_le_prod₀ (fun i _ => hall i)
  exact (not_lt_of_ge hp) hw

theorem erdos1039_radii_bounded {n : ℕ} {roots : Fin n → ℂ}
    (hz : ∀ i, ‖roots i‖ ≤ 1) :
    BddAbove {r : ℝ | 0 < r ∧ ∃ center : ℂ,
      Metric.ball center r ⊆ {w : ℂ | ‖∏ i : Fin n, (w - roots i)‖ < 1}} := by
  refine ⟨4, ?_⟩
  rintro r ⟨hr, c, hc⟩
  by_contra! h
  have hc' : c ∈ Metric.ball 0 (2 : ℝ) :=
    erdos1039_lemniscate_subset hz (hc (Metric.mem_ball_self hr))
  let w := c + (4 : ℂ)
  have hw_dist : ‖w - c‖ = 4 := by
    have he : w - c = (4 : ℂ) := by dsimp [w]; ring
    rw [he]
    norm_num
  have hw : w ∈ Metric.ball c r := by simpa [Metric.mem_ball,dist_eq_norm,hw_dist] using h
  have hw' : w ∈ Metric.ball 0 (2 : ℝ) := erdos1039_lemniscate_subset hz (hc hw)
  have hcn : ‖c‖ < 2 := by simpa [Metric.mem_ball,dist_eq_norm] using hc'
  have hwn : ‖w‖ < 2 := by simpa [Metric.mem_ball,dist_eq_norm] using hw'
  linarith [norm_sub_le w c]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨1 / 64, by norm_num, ?_⟩
  intro n hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrpos : 0 < 1 / (32 * (n : ℝ)) := by positivity
  have hlower : 1 / (32 * (n : ℝ)) ≤ erdos1039GuaranteedInradius n := by
    unfold erdos1039GuaranteedInradius
    apply le_csInf
    · exact ⟨erdos1039Inradius (fun _ : Fin n => 0), fun _ => 0, by simp, rfl⟩
    · rintro r ⟨roots, hroots, rfl⟩
      unfold erdos1039Inradius
      apply le_csSup (erdos1039_radii_bounded hroots)
      exact ⟨hrpos, LemniscateFourier.small_ball hn roots hroots⟩
  apply lt_of_lt_of_le _ hlower
  rw [← div_div]
  exact div_lt_div_of_pos_right (by norm_num) hnR
