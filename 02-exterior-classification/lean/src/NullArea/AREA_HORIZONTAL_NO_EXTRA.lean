import NULL_AREA_HORIZONTAL_BOX_R2

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem nullFlux_horizontal_boundary_integrable {W : ℝ × ℝ → ℝ} (hW : Continuous W)
    {a b : ℝ} (hab : a ≤ b) {H : ℝ → ℝ} {K : NNReal}
    (hLip : LipschitzOnWith K H (Icc a b)) :
    IntegrableOn (fun x => deriv H x * W (x,H x)) (Ioc a b) := by
  have hL : LipschitzOnWith K H (uIcc a b) := by simpa only [uIcc_of_le hab] using hLip
  have hc : ContinuousOn (fun x => W (x,H x)) (uIcc a b) :=
    hW.continuousOn.comp (continuous_id.continuousOn.prodMk hL.continuousOn)
      (fun _ _ => mem_univ _)
  have hi := hL.absolutelyContinuousOnInterval.intervalIntegrable_deriv.mul_continuousOn hc
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi

/-- With the weighted horizontal divergence integrable in the actual
box, the two line integrability premises follow from absolute
continuity and Fubini; neither is an extra flux hypothesis. -/
theorem nullFlux_horizontal_box_fubini {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ]
    {a b l m n : ℝ} (hab : a ≤ b) (hlm : l ≤ m)
    {W : Y → ℝ × ℝ → ℝ} {D : Y → ℝ × ℝ → ℝ} {H : Y → ℝ → ℝ}
    (hin : Integrable (fun p : (Y × ℝ) × ℝ =>
      (Ioo l (H p.1.1 p.1.2)).indicator (fun u => D p.1.1 (p.1.2,u)) p.2)
      ((μ.prod (volume.restrict (Ioc a b))).prod volume))
    (hFiber : ∀ᵐ y ∂μ, ∃ K : NNReal,
      ContDiff ℝ 1 (W y) ∧ LipschitzOnWith K (H y) (Icc a b) ∧
      MapsTo (H y) (Icc a b) (Icc m n) ∧
      movingBoxPrimitive (W y) l (a,H y a) = 0 ∧
      movingBoxPrimitive (W y) l (b,H y b) = 0 ∧
      (∀ x u, D y (x,u) = fderiv ℝ (W y) (x,u) (1,0))) :
    (∫ p : (Y × ℝ) × ℝ,
      (Ioo l (H p.1.1 p.1.2)).indicator (fun u => D p.1.1 (p.1.2,u)) p.2
        ∂(μ.prod (volume.restrict (Ioc a b))).prod volume) =
      -(∫ y, (∫ x in Ioc a b, deriv (H y) x * W y (x,H y x)) ∂μ) := by
  apply nullFlux_horizontal_box μ hab hlm hin
  filter_upwards [hFiber,hin.integral_prod_left.prod_right_ae] with y hy hY
  obtain ⟨K,hW,hLip,hRange,hLo,hHi,hD⟩ := hy
  refine ⟨K,hW,hLip,hRange,hLo,hHi,
    nullFlux_horizontal_boundary_integrable hW.continuous hab hLip,?_,hD⟩
  apply hY.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (hlm.trans (hRange ⟨hx.1.le,hx.2⟩).1)]
  simp_rw [hD]

end
end EMClassification
#print axioms EMClassification.nullFlux_horizontal_boundary_integrable
#print axioms EMClassification.nullFlux_horizontal_box_fubini
