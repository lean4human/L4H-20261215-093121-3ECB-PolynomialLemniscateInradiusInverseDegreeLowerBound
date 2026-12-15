import FourierKernel

open scoped BigOperators ComplexConjugate
open Finset Metric

namespace LemniscateFourier

variable {n : ℕ}

private theorem norm_kernel_comm (a : ℝ) (z w : ℂ) :
    ‖kernel a z w‖ = ‖kernel a w z‖ := by
  have he : conj (kernel a z w) = kernel a w z := by
    unfold kernel
    rw [map_sub, map_one, map_mul, map_mul, Complex.conj_ofReal]
    change 1 - (a : ℂ) * star z * star (star w) = 1 - (a : ℂ) * w * star z
    rw [star_star]
    ring
  rw [← he, Complex.norm_conj]

private theorem offKernel_split (a : ℝ) (u : Fin n → ℂ) (i : Fin n) :
    offKernel a u =
      (∏ k ∈ univ.erase i, ∏ j ∈ (univ.erase k).erase i, ‖kernel a (u k) (u j)‖) *
      (∏ j ∈ univ.erase i, ‖kernel a (u i) (u j)‖) ^ 2 := by
  unfold offKernel
  rw [← Finset.prod_erase_mul _ _ (mem_univ i), pow_two, ← mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine prod_congr rfl fun k hk => ?_
  rw [← norm_kernel_comm a (u k) (u i)]
  exact (Finset.prod_erase_mul _ _ (mem_erase.mpr ⟨(mem_erase.mp hk).1.symm, mem_univ i⟩)).symm

private theorem offKernel_replace (a : ℝ) (u : Fin n → ℂ) (i : Fin n)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ offKernel a (Function.update u i z) ≤
      offKernel a (Function.update u i v) := by
  let p (w : ℂ) := ∏ j ∈ univ.erase i, kernel a w (u j)
  have hp : Differentiable ℂ p := by
    unfold p kernel
    fun_prop
  have hmem : (1 : ℂ) ∈ sphere 0 1 := by simp
  obtain ⟨v, hv, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    ⟨1, hmem⟩ hp.continuous.norm.continuousOn
  refine ⟨v, mem_sphere_zero_iff_norm.mp hv, ?_⟩
  rw [offKernel_split a _ i, offKernel_split a _ i]
  have hf (w : ℂ) :
      (∏ k ∈ univ.erase i, ∏ j ∈ (univ.erase k).erase i,
        ‖kernel a (Function.update u i w k) (Function.update u i w j)‖) =
      ∏ k ∈ univ.erase i, ∏ j ∈ (univ.erase k).erase i, ‖kernel a (u k) (u j)‖ := by
    refine prod_congr rfl fun k hk => prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hk).1, Function.update_of_ne (mem_erase.mp hj).1]
  have hr (w : ℂ) :
      (∏ j ∈ univ.erase i, ‖kernel a (Function.update u i w i)
        (Function.update u i w j)‖) = ‖p w‖ := by
    simp only [Function.update_self, p, norm_prod]
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [hf, hf, hr, hr]
  gcongr
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1)
    isBounded_ball hp.diffContOnCl (fun w hw => hmax (frontier_ball_subset_sphere hw))
  rw [closure_ball _ (by norm_num)]
  exact mem_closedBall_zero_iff.mpr hz

private theorem offKernel_update_at (a : ℝ) (u : Fin n → ℂ) (i : Fin n)
    (hu : ‖u i‖ ≤ 1) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ offKernel a u ≤ offKernel a (Function.update u i v) := by
  obtain ⟨v, hv, h⟩ := offKernel_replace a u i (u i) hu
  exact ⟨v, hv, by simpa only [Function.update_eq_self] using h⟩

theorem offKernel_disk (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (ha2 : (1 : ℝ) / 2 ≤ a ^ (2 * n)) (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) :
    offKernel a u ≤ (1 - a)⁻¹ ^ n * Real.exp (-(n : ℝ) / 8) := by
  have go (s : Finset (Fin n)) (u : Fin n → ℂ) (hU : ∀ i, ‖u i‖ ≤ 1)
      (hS : ∀ i ∉ s, ‖u i‖ = 1) :
      offKernel a u ≤ (1 - a)⁻¹ ^ n * Real.exp (-(n : ℝ) / 8) := by
    induction s using Finset.induction_on generalizing u with
    | empty => exact offKernel_boundary hn ha ha' ha2 u fun i => hS i (notMem_empty i)
    | @insert i s hi ih =>
      obtain ⟨v, hv, h⟩ := offKernel_update_at a u i (hU i)
      refine h.trans (ih _ ?_ ?_)
      · intro j
        by_cases he : j = i
        · subst j
          simp [hv]
        · simpa only [Function.update_of_ne he] using hU j
      · intro j hj
        by_cases he : j = i
        · subst j
          simp [hv]
        · rw [Function.update_of_ne he]
          exact hS j (by simpa [he] using hj)
  exact go univ u hu (by simp)

end LemniscateFourier
