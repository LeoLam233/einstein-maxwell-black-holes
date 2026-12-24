import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_AFFINE_SEGMENT_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_ORIGINAL_DIRECTION_PHASEOUT

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.original_radial_null_past_from_initial_past
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    (q : ℝ → GeodesicState) {r : ℝ} (hr : 0 ≤ r)
    (hq : TrueGeodesicArc (coordTensor H.g p) O q (Icc 0 r))
    (hN : chartB (coordTensor H.g p) (q 0).1 (q 0).2 (q 0).2 = 0)
    (hPast : 0 < chartB (coordTensor H.g p) (q 0).1 (q 0).2
      (writtenTime H.timeDirection p (q 0).1)) :
    ∀ t ∈ Icc 0 r, 0 < chartB (coordTensor H.g p) (q t).1 (q t).2
      (writtenTime H.timeDirection p (q t).1) := by
  intro a ha
  let v := fun t => geodesicStateScale (-1) (q (a+(-1:ℝ)*t))
  have hMap : MapsTo (fun t : ℝ => a+(-1:ℝ)*t) (Icc 0 a) (Icc 0 r) :=
    fun t ht => ⟨by linarith [ht.2],by linarith [ht.1,ha.2]⟩
  have hv : TrueGeodesicArc (coordTensor H.g p) O v (Icc 0 a) :=
    trueGeodesicArc_affine_segment _ O q _ _ a (-1) hq hMap
  have h0 : v 0 = ((q a).1,-(q a).2) := by
    simp only [v,mul_zero,add_zero,geodesicStateScale_apply,neg_one_smul]
  have h1 : v a = ((q 0).1,-(q 0).2) := by
    simp only [v,neg_one_mul,add_neg_cancel,geodesicStateScale_apply,neg_one_smul]
  let c := phaseOut p ∘ v
  have hc : ∀ t ∈ Icc 0 a, H.GeoAt c t :=
    fun t ht => H.geoAt_out (ho (hv t ht).1) (hv t ht).2
  have hE : H.flightEnergy (c a) = 0 := by
    change H.flightEnergy (phaseOut p (v a)) = 0
    rw [h1]
    let e := extChartAt STModel p
    change H.g (e.symm (q 0).1) (mfderiv STModel STModel e.symm (q 0).1 (-(q 0).2))
      (mfderiv STModel STModel e.symm (q 0).1 (-(q 0).2)) = 0
    rw [← chartB_physical H.g p]
    let G := chartB (coordTensor H.g p) (q 0).1
    let w := (q 0).2
    change G (-w) (-w) = 0
    rw [map_neg (G (-w)),map_neg G,neg_apply,neg_neg]
    exact hN
  have hV : H.flightDirection (c a) < 0 := by
    change H.flightDirection (phaseOut p (v a)) < 0
    rw [h1,H.original_flightDirection_phaseOut_written p _ _
      (ho (hq 0 (left_mem_Icc.mpr hr)).1),map_neg,neg_apply]
    exact neg_lt_zero.mpr hPast
  have h := (future_null_on_flight hc ha.1 hE hV 0 (left_mem_Icc.mpr ha.1)).2
  change H.flightDirection (phaseOut p (v 0)) < 0 at h
  rw [h0,H.original_flightDirection_phaseOut_written p _ _ (ho (hq a ha).1),
    map_neg,neg_apply] at h
  exact neg_lt_zero.mp h

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_radial_null_past_from_initial_past