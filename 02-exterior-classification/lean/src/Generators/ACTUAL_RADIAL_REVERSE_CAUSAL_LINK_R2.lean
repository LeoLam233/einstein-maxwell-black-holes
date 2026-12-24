import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_AFFINE_SEGMENT_R3
import RAY_ACTUAL_FLIGHT_IN_CAUSAL_R3
import GEODESIC_ACTUAL_NORMAL_STATION

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The reverse of the actual inward radial arc supplies the real
future causal link to its edge point. No chronology for the added
radial curve is assumed. -/
theorem ClassificationInput.actual_inward_radial_arc_reaches_edge_in_reverse
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    (q : ℝ → GeodesicState) {r : ℝ} (hr : 0 < r)
    (hq : TrueGeodesicArc (coordTensor H.g p) O q (Icc 0 r))
    (hNull : chartB (coordTensor H.g p) (q 0).1 (q 0).2 (q 0).2 = 0)
    (hPast : 0 < chartB (coordTensor H.g p) (q 0).1 (q 0).2
      (writtenTime H.timeDirection p (q 0).1)) :
    ∀ a ∈ Ioc 0 r, CausalReach H.g H.timeDirection
      ((extChartAt STModel p).symm (q a).1) ((extChartAt STModel p).symm (q 0).1) := by
  intro a ha
  let e := extChartAt STModel p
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
  have hy : (q 0).1 ∈ e.target := ho (hq 0 (left_mem_Icc.mpr hr.le)).1
  have hE : H.flightEnergy (c a) = 0 := by
    change H.flightEnergy (phaseOut p (v a)) = 0
    rw [h1]
    change H.g (e.symm (q 0).1) (mfderiv STModel STModel e.symm (q 0).1 (-(q 0).2))
      (mfderiv STModel STModel e.symm (q 0).1 (-(q 0).2)) = 0
    rw [← chartB_physical H.g p]
    let G := chartB (coordTensor H.g p) (q 0).1
    let w := (q 0).2
    change G (-w) (-w) = 0
    rw [map_neg (G (-w)),map_neg G,neg_apply,neg_neg]
    exact hNull
  have hV : H.flightDirection (c a) < 0 := by
    have he := chartB_read_time H.g H.timeDirection p (e.symm (q 0).1) (e.map_target hy) (-(q 0).2)
    have hInv : e (e.symm (q 0).1) = (q 0).1 := e.right_inv hy
    change chartB (coordTensor H.g p) (e (e.symm (q 0).1)) (-(q 0).2)
      (writtenTime H.timeDirection p (e (e.symm (q 0).1))) =
      H.g (e.symm (q 0).1) (mfderiv STModel STModel e.symm (e (e.symm (q 0).1)) (-(q 0).2))
        (H.timeDirection (e.symm (q 0).1)) at he
    rw [hInv] at he
    change H.flightDirection (phaseOut p (v a)) < 0
    rw [h1]
    change H.g (e.symm (q 0).1) (mfderiv STModel STModel e.symm (q 0).1 (-(q 0).2))
      (H.timeDirection (e.symm (q 0).1)) < 0
    rw [← he,map_neg,neg_apply]
    exact neg_lt_zero.mpr hPast
  have hC := future_null_on_flight hc ha.1.le hE hV
  have hD : MapsTo (Prod.fst ∘ c) (Icc 0 a) (univ : Set M) :=
    fun _ _ => mem_univ _
  obtain ⟨f,hf0,hf1,_,hfc,hfJet⟩ :=
    geodesic_piece_of_subinterval hc hD hC (left_mem_Icc.mpr ha.1.le)
      (right_mem_Icc.mpr ha.1.le) ha.1
  apply Relation.ReflTransGen.single
  exact ⟨f,hf0.trans (by change ((phaseOut p (v 0)).1) = _; rw [h0]; rfl),
    hf1.trans (by change ((phaseOut p (v a)).1) = _; rw [h1]; rfl),
    hfc,hfJet⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_inward_radial_arc_reaches_edge_in_reverse