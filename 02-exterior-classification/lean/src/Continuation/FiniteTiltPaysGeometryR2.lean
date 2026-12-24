import C30RLead14NativeFiniteOldPriceR2
import C30RLead14AffinePreservesTrueGraphR3
import C30RLead14MaximalActualWeakR3
import C30RLead14TiltedLapseV3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

theorem c30rLead14_old_normal_repack_read_is_exactly_the_real_tilted_slope
    (G : Cov2) (u : SpaceModel→ℝ) (y : SpaceModel) :
    let p := c30rLead14OldGraphEvent u y
    c30rLead14OldGraphSlope u p=actualGraphVerticalPhysicalSlope u p ∧
    stationaryGraphPressure G (c30rLead14OldGraphSlope u) p=
      stationaryGraphPressure G (actualGraphVerticalPhysicalSlope u) p ∧
    stationaryGraphNormalCoord G (c30rLead14OldGraphSlope u) p=
      stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope u) p := by
  intro p
  have R : c30rLead14OldGraphSlope u p=actualGraphVerticalPhysicalSlope u p :=
    (funext (c30rLead14OldGraphSlope_reads u y)).trans
      (c30rLead14_true_tilted_written_slope_at_the_graph u y).symm
  refine ⟨R,?_,?_⟩
  · unfold stationaryGraphPressure
    rw [R]
  · unfold stationaryGraphNormalCoord stationaryGraphPressure
    rw [R]

theorem c30rLead14_native_jet_lapse_is_the_true_classical_tilted_normal
    (G : ℝ→Cov2) (s : ℝ) (v : SpaceModel) (w : SpaceModel→ℝ) (x : SpaceModel) :
    c30rLead14SignedLapseAtJointJet G (actualGraphAffineTiltedKillingColumn v)
      (s,actualGraphFullJetDisplay w x)=
    -chartB (G s) (actualGraphTiltedRepackImmersion w x)
      (stationaryGraphNormalCoord (G s) (actualGraphVerticalPhysicalSlope w)
        (actualGraphTiltedRepackImmersion w x)) (actualGraphAffineTiltedKillingColumn v) := by
  have ey : actualGraphNativeFullJetEvent (actualGraphFullJetDisplay w x)=
      actualGraphTiltedRepackImmersion w x := rfl
  have esp : (fun i => (actualGraphFullJetDisplay w x).2.2 i)=
      actualGraphVerticalPhysicalSlope w (actualGraphTiltedRepackImmersion w x) := by
    rw [c30rLead14_true_tilted_written_slope_at_the_graph]
    funext i
    exact actualGraph_same_regraph_actual_slope_in_Appendix_axis w x i
  unfold c30rLead14SignedLapseAtJointJet
  rw [show (s,actualGraphFullJetDisplay w x).1=s from rfl,ey]
  unfold stationaryGraphNormalCoord stationaryGraphPressure
  rw [←esp]

set_option maxHeartbeats 0 in
/-- On a genuine finite implicit regraph, the original graph witness
pays a strict tilted pressure without an old Killing lapse floor and
retains its genuine maximal trace. At this step the old chart graph
metric is nonsingular as a conclusion of its own spacelikeness. -/
theorem c30rLead14_one_original_graph_price_pays_pressure_lapse_and_classical_maximality_of_its_own_tilt
    (G : Cov2) (v : SpaceModel) (u w : SpaceModel→ℝ)
    (O : Set SpaceModel) (Oo : IsOpen O) (x : SpaceModel) (X : x∈O)
    (wS : ContDiffOn ℝ 2 w O)
    (uC : ContDiffAt ℝ 2 u (c30rLead14TrueTiltSpaceProjection v w x))
    (roots : ∀ y∈O,w y=u (c30rLead14TrueTiltSpaceProjection v w y))
    (S : ∀ z i l,G z i l=G z l i)
    (U : Set SpaceTimeModel) (Uo : IsOpen U)
    (V : SpaceTimeModel→SpaceTimeModel) (C : ChartCone G U V)
    (con : ∀ z∈U,MetricConnectionAt G z)
    (mem : actualGraphTiltedRepackImmersion u (c30rLead14TrueTiltSpaceProjection v w x)∈U)
    (D : (G (actualGraphTiltedRepackImmersion u (c30rLead14TrueTiltSpaceProjection v w x))).det<0)
    (A M B δ : ℝ) (A0 : 0≤A) (M0 : 0≤M) (B0 : 0≤B) (δ0 : 0<δ)
    (E : C30RLead14OneActualOldGraphNormalPrice G u v (c30rLead14TrueTiltSpaceProjection v w x) A M δ)
    (Wb : actualGraphWrittenCoordinateBound B (actualAxisRepack.symm (1,v))) :
    let P := c30rLead14TrueTiltSpaceProjection v w
    let G' := nullFluxBoxMetric G 0 (c30rLead14TiltWritten v)
    let j := actualGraphTiltedRepackImmersion u
    let j' := actualGraphTiltedRepackImmersion w
    let n := stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope u) ∘ j
    let n' := stationaryGraphNormalCoord G' (actualGraphVerticalPhysicalSlope w) ∘ j'
    MetricJetAt G' (j' x) →
    IsUnit (G' (j' x)).det →
    (G' (j' x)).transpose=G' (j' x) →
    actualGraphImmersionMaximalGauge G j n (P x)=0 →
    ((1+16*A*M*B)⁻¹)^2≤actualGraphNativeFullJetPressure G' (actualGraphFullJetDisplay w x) ∧
    -chartB G' (j' x) (n' x) (actualGraphAffineTiltedKillingColumn v)=
      -chartB G (j (P x)) (n (P x)) (eAxis 0) ∧
    actualGraphImmersionMaximalGauge G' j' n' x=0 := by
  intro P G' j j' n n' gJ gD gS oldmax
  let y := P x
  let z := j y
  let W := actualAxisRepack.symm (1,v)
  let L := 1+16*A*M*B
  let p := actualGraphVerticalPhysicalSlope u
  have L0 : 0<L := by dsimp only [L]; positivity
  obtain ⟨_,Epress,Enorm⟩ := c30rLead14_old_normal_repack_read_is_exactly_the_real_tilted_slope G u y
  have po : 0<stationaryGraphPressure G p z := Epress ▸ E.pressure
  have no : stationaryGraphNormalCoord G (c30rLead14OldGraphSlope u) z=n y := Enorm
  have nw : actualGraphWrittenCoordinateBound M (n y) := no ▸ E.normalPrice
  have zS : (G z).transpose=G z := E.symm
  have si : ((G z)⁻¹).transpose=(G z)⁻¹ := by rw [Matrix.transpose_nonsing_inv,zS]
  have jp : DifferentiableAt ℝ u y := uC.differentiableAt (by decide)
  obtain ⟨unit,orth⟩ := actualGraph_same_tilted_vertical_pressure_pays_the_unit_normal_and_orthogonality_of_the_true_height
    G u y jp E.symm E.det si po
  have Hdet : IsUnit (actualGraphImmersionNativeH G j y).det := by
    apply actualGraph_a_true_strict_positive_spatial_quadratic_form_has_its_own_nonsingular_matrix
    exact actualGraph_the_original_written_chart_cone_pays_strict_positivity_of_the_same_tilted_graph_tangents
      G U V C u y jp mem (n y) unit orth
  obtain ⟨J,F,Nf,Wf⟩ := E.frame
  have nf : 0<J (n y) 0 := no ▸ Nf
  have l0 : 0< -chartB G z (n y) W := δ0.trans_le
    (c30rLead14_actual_future_vertical_has_its_own_uniform_normal_pair_floor G z (n y) W J F
      (c30rLead14_written_symm_of_same_matrix G z · · (S z)) unit nf Wf δ δ0 E.timePrice)
  have pay := actualGraph_observer_bilinear_coordinate_bound G z (n y) W A M B A0 M0 E.metricPrice nw Wb
  have lP : -chartB G z (n y) W≤L := by
    have r := (neg_le_abs (chartB G z (n y) W)).trans pay
    dsimp only [L]
    linarith only [r]
  have near : ∀ᶠ q in 𝓝 z,MetricConnectionAt G q := (Uo.eventually_mem mem).mono (fun q Q=>con q Q)
  have jet := (C.metric z mem).1
  have done := c30rLead14_same_real_affine_tilt_preserves_normal_lapse_and_maximal_trace
    G v u w O Oo x X wS uC roots S near jet D po L L0 l0 lP gJ gD gS Hdet oldmax
  exact ⟨done.1,done.2.2.1,done.2.2.2⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_one_original_graph_price_pays_pressure_lapse_and_classical_maximality_of_its_own_tilt
