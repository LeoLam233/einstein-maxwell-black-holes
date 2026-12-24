import TOD6_HORIZON_NULL_UPPER_GRAPH_TEST_FLUX_ZERO_R2

open Set MeasureTheory Metric
namespace EMClassification

/-- Actual endpoint and product integrability of the continuous chart
jet on a genuine compact ray-parameter rectangle. -/
theorem horizon_support_rectangular_jet_integrability
    {a b r : ℝ} (hab : a ≤ b) (D : ℝ × LabelPlane → ℝ)
    (w : LabelPlane → ℝ)
    (hD : ContinuousOn D (Icc a b ×ˢ closedBall (0 : LabelPlane) r))
    (hw : ContinuousOn w (closedBall (0 : LabelPlane) r)) :
    (∀ y ∈ closedBall (0 : LabelPlane) r,
        IntervalIntegrable (fun t => D (t,y)) volume a b) ∧
    Integrable (fun p : ℝ × LabelPlane => w p.2 * D p)
      (((volume : Measure ℝ).restrict (Ioc a b)).prod
        ((volume : Measure LabelPlane).restrict (closedBall (0 : LabelPlane) r))) := by
  constructor
  · intro y hy
    have hC : ContinuousOn (fun t : ℝ => D (t,y)) (Icc a b) :=
      hD.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ ht => ⟨ht,hy⟩)
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab]
  · have hC : ContinuousOn (fun p : ℝ × LabelPlane => w p.2 * D p)
        (Icc a b ×ˢ closedBall (0 : LabelPlane) r) :=
      (hw.comp continuous_snd.continuousOn (fun _ h => h.2)).mul hD
    have hI := hC.integrableOn_compact (μ := (volume : Measure ℝ).prod
      (volume : Measure LabelPlane)) (isCompact_Icc.prod (isCompact_closedBall _ _))
    rw [Measure.prod_restrict]
    · exact hI.mono_set (Set.prod_mono (fun _ h => ⟨h.1.le,h.2⟩) Subset.rfl)

end EMClassification
#print axioms EMClassification.horizon_support_rectangular_jet_integrability