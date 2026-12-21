import AreaLaw.S03_InitialBox.BufferDiscount

/-!
# §3.2 in three dimensions: the weight budget of D3.6 is not small

`docs/3D/Targets.md`, C.2. In Lemma 3.2 the filters on the nested boxes `X_j` carry weights of
total mass two, and D3.10 (i) needs `C ℰ / Δ ≤ 1/4` for all `r`, where `ℰ = ∑_j (r + d_j) a_j²`
(D3.6). The factor `r + d_j` is the order of the number of interaction terms split by a planar
box of radius `r + d_j` (D3.5 (e)).

For a cubic box of radius `r + d_j` that number is of order `(r + d_j)²`. This file proves that
with the weight `(r + d_j)²` every choice of weights `b_j` of total mass two has
`∑_j (r + d_j)² b_j² ≥ 8 D r`. So for no `C_pad` does the analogue of D3.10 (i) hold for all `r`.

This is a statement about the quantity that the proof of Lemma 3.2 bounds. It does not say that
`OpenAI.InitialBoxEstimate3D` is false, and it does not say that a buffered entropy estimate
with a surface error is false on `ℤ³`.
-/

namespace AreaLaw

open Finset

section D36_3D

variable {r D : ℕ}

/-- `∑_{j=1}^n 1/(r + d_j)² ≤ (1/D) (1/(2r) - 1/(2r + nD))`: each summand is at most
`1/((r + d_{j-1})(r + d_j))`, and these telescope. -/
theorem sum_one_div_sq_le_telescope (hD : 0 < D) (hr : 1 ≤ r) (n : ℕ) :
    ∑ j ∈ Icc 1 n, 1 / ((r + d r D j : ℕ) : ℝ) ^ 2 ≤
      1 / (D : ℝ) * (1 / (2 * r) - 1 / (2 * r + n * D)) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hx : (0 : ℝ) < 2 * r + n * D := by positivity
    have hy : (0 : ℝ) < 2 * r + n * D + D := by positivity
    have hcast : ((r + d r D (n + 1) : ℕ) : ℝ) = 2 * r + n * D + D := by
      simp only [d]; push_cast; ring
    have hstep : 1 / (2 * (r : ℝ) + n * D + D) ^ 2 ≤
        1 / (D : ℝ) * (1 / (2 * r + n * D) - 1 / (2 * r + n * D + D)) := by
      have heq : 1 / (D : ℝ) * (1 / (2 * r + n * D) - 1 / (2 * r + n * D + D)) =
          1 / ((2 * r + n * D) * (2 * r + n * D + D)) := by
        field_simp; ring
      rw [heq]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    rw [hcast]
    calc ∑ j ∈ Icc 1 n, 1 / ((r + d r D j : ℕ) : ℝ) ^ 2 + 1 / (2 * (r : ℝ) + n * D + D) ^ 2
        ≤ 1 / (D : ℝ) * (1 / (2 * r) - 1 / (2 * r + n * D)) +
          1 / (D : ℝ) * (1 / (2 * r + n * D) - 1 / (2 * r + n * D + D)) := add_le_add ih hstep
      _ = 1 / (D : ℝ) * (1 / (2 * r) - 1 / (2 * r + (n + 1 : ℕ) * D)) := by push_cast; ring

/-- `∑_{j=1}^n 1/(r + d_j)² ≤ 1/(2 r D)` for every `n`: in contrast with the harmonic sum
`Z_r` of D3.6, the sum does not grow with the number of boxes. -/
theorem sum_one_div_sq_le (hD : 0 < D) (hr : 1 ≤ r) (n : ℕ) :
    ∑ j ∈ Icc 1 n, 1 / ((r + d r D j : ℕ) : ℝ) ^ 2 ≤ 1 / (2 * (r : ℝ) * D) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  refine (sum_one_div_sq_le_telescope hD hr n).trans ?_
  have h : (0 : ℝ) ≤ 1 / (2 * r + n * D) := by positivity
  calc 1 / (D : ℝ) * (1 / (2 * r) - 1 / (2 * r + n * D))
      ≤ 1 / (D : ℝ) * (1 / (2 * r)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ = 1 / (2 * (r : ℝ) * D) := by field_simp

/-- Cauchy–Schwarz with the weight `(r + d_j)²`: for every `n` and all real `b_j`,
`(∑_j b_j)² ≤ (∑_j (r + d_j)² b_j²) / (2 r D)`. -/
theorem sq_sum_le_sum_sq_mul_sq_div (hD : 0 < D) (hr : 1 ≤ r) (n : ℕ) (b : ℕ → ℝ) :
    (∑ j ∈ Icc 1 n, b j) ^ 2 ≤
      (∑ j ∈ Icc 1 n, ((r + d r D j : ℕ) : ℝ) ^ 2 * b j ^ 2) / (2 * (r : ℝ) * D) := by
  have hc : ∀ j, (0 : ℝ) < ((r + d r D j : ℕ) : ℝ) := fun j => by
    have : 0 < r + d r D j := by omega
    exact_mod_cast this
  have hcs := sum_mul_sq_le_sq_mul_sq (Icc 1 n)
    (fun j => ((r + d r D j : ℕ) : ℝ) * b j) (fun j => 1 / ((r + d r D j : ℕ) : ℝ))
  have h1 : ∑ j ∈ Icc 1 n, ((r + d r D j : ℕ) : ℝ) * b j * (1 / ((r + d r D j : ℕ) : ℝ)) =
      ∑ j ∈ Icc 1 n, b j := sum_congr rfl fun j _ => by field_simp [(hc j).ne']
  have h2 : ∑ j ∈ Icc 1 n, (((r + d r D j : ℕ) : ℝ) * b j) ^ 2 =
      ∑ j ∈ Icc 1 n, ((r + d r D j : ℕ) : ℝ) ^ 2 * b j ^ 2 :=
    sum_congr rfl fun j _ => by ring
  have h3 : ∑ j ∈ Icc 1 n, (1 / ((r + d r D j : ℕ) : ℝ)) ^ 2 =
      ∑ j ∈ Icc 1 n, 1 / ((r + d r D j : ℕ) : ℝ) ^ 2 :=
    sum_congr rfl fun j _ => by rw [div_pow, one_pow]
  rw [h1, h2, h3] at hcs
  have hnn : (0 : ℝ) ≤ ∑ j ∈ Icc 1 n, ((r + d r D j : ℕ) : ℝ) ^ 2 * b j ^ 2 :=
    sum_nonneg fun j _ => by positivity
  calc (∑ j ∈ Icc 1 n, b j) ^ 2
      ≤ (∑ j ∈ Icc 1 n, ((r + d r D j : ℕ) : ℝ) ^ 2 * b j ^ 2) *
          ∑ j ∈ Icc 1 n, 1 / ((r + d r D j : ℕ) : ℝ) ^ 2 := hcs
    _ ≤ (∑ j ∈ Icc 1 n, ((r + d r D j : ℕ) : ℝ) ^ 2 * b j ^ 2) * (1 / (2 * (r : ℝ) * D)) :=
        mul_le_mul_of_nonneg_left (sum_one_div_sq_le hD hr n) hnn
    _ = _ := by rw [mul_one_div]

/-- The three-dimensional counterpart of the minimum in D3.6: weights `b_j` of total mass two
have `∑_j (r + d_j)² b_j² ≥ 8 D r`, whatever the number of boxes. -/
theorem eight_mul_le_sum_sq_mul_sq (hD : 0 < D) (hr : 1 ≤ r) (n : ℕ) {b : ℕ → ℝ}
    (hb : ∑ j ∈ Icc 1 n, b j = 2) :
    8 * (D : ℝ) * r ≤ ∑ j ∈ Icc 1 n, ((r + d r D j : ℕ) : ℝ) ^ 2 * b j ^ 2 := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h := sq_sum_le_sum_sq_mul_sq_div hD hr n b
  rw [hb, le_div_iff₀ (by positivity)] at h
  linarith

/-- The analogue of D3.10 (i) with the weight `(r + d_j)²` fails for every `C_pad`: for `C > 0`
and `Δ > 0` there is `r ≥ 1` at which every choice of weights of total mass two on the boxes
`1 ≤ j ≤ m` gives `C (∑_j (r + d_j)² b_j²) / Δ > 1/4`. (For `D + 1 < C_pad` and `r ≥ 1` one has
`m ≥ 1`, so such weights exist.) -/
theorem exists_one_fourth_lt_of_sq_weight (hD : 0 < D) {C Δ : ℝ} (hC : 0 < C) (hΔ : 0 < Δ)
    (Cpad : ℕ) :
    ∃ r, 1 ≤ r ∧ ∀ b : ℕ → ℝ, ∑ j ∈ Icc 1 (m Cpad r D), b j = 2 →
      1 / 4 < C * (∑ j ∈ Icc 1 (m Cpad r D), ((r + d r D j : ℕ) : ℝ) ^ 2 * b j ^ 2) / Δ := by
  have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  obtain ⟨r, hr⟩ := exists_nat_gt (Δ / C)
  have hr1 : 1 ≤ r := by
    have : (0 : ℝ) < r := (div_pos hΔ hC).trans hr
    exact_mod_cast this
  refine ⟨r, hr1, fun b hb => ?_⟩
  have h8 := eight_mul_le_sum_sq_mul_sq hD hr1 (m Cpad r D) hb
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  rw [div_lt_iff₀ hC] at hr
  rw [lt_div_iff₀ hΔ]
  have : Δ < C * (8 * (D : ℝ) * r) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h8 hC.le]

end D36_3D

end AreaLaw
