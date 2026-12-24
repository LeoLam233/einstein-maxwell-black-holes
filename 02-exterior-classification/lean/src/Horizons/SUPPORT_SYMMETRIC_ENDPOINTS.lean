import TOD6_HORIZON_UPPER_SUPPORT_TEST_SUPPORT_R2

open Set Function Metric
namespace EMClassification
noncomputable section

/-- The genuine generator endpoints are excluded from the smaller
horizontally projected box, even if its spatial coordinates are
skewed in the original spacetime chart. -/
theorem horizon_support_test_symmetric_endpoints
    (P : SpaceModel → SpaceTimeModel) (φ : SpaceTimeModel → ℝ)
    {r s : ℝ} (hs : s < r) (hs₀ : 0 < s)
    (hI : InjOn (nullAreaGraphProjection ∘ P)
      (rayParameterFrame.symm ⁻¹' (Icc (-r) r ×ˢ closedBall (0 : LabelPlane) r)))
    (hφ : nullAreaGraphProjection '' tsupport φ ⊆
      (nullAreaGraphProjection ∘ P) ''
        (rayParameterFrame.symm ⁻¹' (Icc (-s) s ×ˢ closedBall (0 : LabelPlane) s))) :
    ∀ y ∈ closedBall (0 : LabelPlane) r,
      φ (P (rayParameterFrame (-r,y))) = 0 ∧
      φ (P (rayParameterFrame (r,y))) = 0 := by
  have hr : 0 < r := hs₀.trans hs
  have hi : (rayParameterFrame.symm ⁻¹' (Icc (-s) s ×ˢ closedBall (0 : LabelPlane) s)) ⊆
      (rayParameterFrame.symm ⁻¹' (Icc (-r) r ×ˢ closedBall (0 : LabelPlane) r)) :=
    preimage_mono (prod_mono (Icc_subset_Icc (by linarith) hs.le) (closedBall_subset_closedBall hs.le))
  intro y hy
  have hEnd {t : ℝ} (ht : t ∈ Icc (-r) r) (hnt : t ∉ Icc (-s) s) :
      φ (P (rayParameterFrame (t,y))) = 0 := by
    apply horizon_support_test_endpoint_zero P φ hi hI hφ
    · simpa only [mem_preimage,ContinuousLinearEquiv.symm_apply_apply,mem_prod] using And.intro ht hy
    · simp only [mem_preimage,ContinuousLinearEquiv.symm_apply_apply,mem_prod]
      exact fun h => hnt h.1
  exact ⟨hEnd ⟨le_rfl,by linarith⟩ (fun h => (not_le_of_gt (neg_lt_neg hs)) h.1),
    hEnd ⟨by linarith,le_rfl⟩ (fun h => (not_le_of_gt hs) h.2)⟩

end
end EMClassification
#print axioms EMClassification.horizon_support_test_symmetric_endpoints