-- trureturing-ref: 482a3f0f7c06959e5e8cdb951f7e82cf17c17b0c
import Target
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.ProfileHalfGap

private theorem half_gap_stationarity_strictMonoOn {A D w : ℝ}
    (hA : 0 < A) (hD : 0 ≤ D) :
    StrictMonoOn (fun y : ℝ => 2 * y^4 * (A * y + D * max 0 (y - w))) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hFifth : x^5 < y^5 := pow_lt_pow_left₀ hxy hx0 (by decide)
  have hFourth : x^4 ≤ y^4 := pow_le_pow_left₀ hx0 hxy.le _
  have hPart : max 0 (x - w) ≤ max 0 (y - w) :=
    max_le_max (le_refl _) (sub_le_sub_right hxy.le _)
  have hProduct := mul_le_mul hFourth hPart (le_max_left _ _) (pow_nonneg hy0 _)
  have hStrict := mul_lt_mul_of_pos_left hFifth (show 0 < 2 * A by positivity)
  have hWeak := mul_le_mul_of_nonneg_left hProduct (show 0 ≤ 2 * D by positivity)
  change 2 * x^4 * (A * x + D * max 0 (x - w)) <
    2 * y^4 * (A * y + D * max 0 (y - w))
  linarith only [hStrict, hWeak]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro A b D hA hb hD k F
  obtain ⟨z, hProfile, hOffset, _⟩ :=
    D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.ProfileHalfGap.centered_profile_optimizer
      hA hb hD
  refine ⟨z, ?_, ?_⟩
  · intro w
    obtain ⟨hRange, hRoot, _, hUpstreamGap, _, hPlateau, hActive⟩ := hProfile w
    have hz : 0 < z w := hRange.1
    have hGap : ∀ y > 0, A * (y - z w)^2 ≤ F w y - F w (z w) := hUpstreamGap
    refine ⟨hz, ?_, ?_, hGap, hPlateau, hActive⟩
    · intro y hy
      constructor
      · intro hEquation
        exact (half_gap_stationarity_strictMonoOn (w := w) hA hD.le).injOn
          hy.le hz.le (hEquation.trans hRoot.symm)
      · rintro rfl
        exact hRoot
    · intro y hy
      constructor
      · intro hMinimum
        have hUpper := hMinimum (z w) hz
        by_contra hNe
        have hDiff : y - z w ≠ 0 := sub_ne_zero.mpr hNe
        have hSquare : 0 < (y - z w)^2 :=
          lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hDiff).symm
        have hPositive := mul_pos hA hSquare
        linarith only [hPositive, hGap y hy, hUpper]
      · rintro rfl t ht
        have hNonneg : 0 ≤ A * (t - z w)^2 := mul_nonneg hA.le (sq_nonneg _)
        exact sub_nonneg.mp (hNonneg.trans (hGap t ht))
  · intro w₁ w₂ hw
    obtain ⟨hMonotone, hUpper⟩ := hOffset w₁ w₂ hw
    refine ⟨hMonotone, hUpper.trans ?_⟩
    have hDenom : A + D ≤ 5 * A + D := by linarith only [hA]
    exact div_le_div_of_nonneg_left
      (mul_nonneg hD.le (sub_nonneg.mpr hw)) (add_pos hA hD) hDenom
