import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_REGISTERED_CURRENT
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C1_CURRENT_PIOLA_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_GRAPH_SLOPE_SAME_C2_HEIGHT_R2
import TOD4_GRAPH_ACTUAL_VERTICAL_APPENDIX_FULL_JET_R4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_pressure_scalar_under_same_real_stationary_tangent_block
    (G G' : Cov2) (p p' : GraphSlopeField) (x y : SpaceTimeModel) (J : Matrix Ix3 Ix3 ℝ)
    (j : IsUnit J.det) (gI : IsUnit (G x).det)
    (s : ((G x)⁻¹).transpose=(G x)⁻¹) (s' : ((G' y)⁻¹).transpose=(G' y)⁻¹)
    (gR : G' y=(actualFillingStationaryBlock J).transpose*(G x)*actualFillingStationaryBlock J)
    (pR : p' y=J.transpose.mulVec (p x)) :
    stationaryGraphPressure G' p' y=stationaryGraphPressure G p x := by
  let C := actualFillingStationaryBlock J
  let K := actualFillingStationaryBlock J⁻¹
  let Q := (G x)⁻¹
  let a := actualFillingTimeGraphConormal (p x)
  let a' := actualFillingTimeGraphConormal (p' y)
  have CK : C*K=1 := by
    change actualFillingStationaryBlock J*actualFillingStationaryBlock J⁻¹=_
    rw [actualFilling_stationary_block_product,Matrix.mul_nonsing_inv _ j,actualFilling_stationary_block_one]
  have f : a'=C.transpose.mulVec a := by
    change actualFillingTimeGraphConormal (p' y)=_
    rw [pR]
    exact (actualFilling_stationary_block_conormal_pull_same J (p x)).symm
  have q : (G' y)⁻¹=K*Q*K.transpose := by
    rw [gR]
    exact actualFilling_stationary_written_inverse_pull J (G x) j gI
  calc
    _ = -(a' ⬝ᵥ ((G' y)⁻¹).mulVec a') := actualFilling_true_pressure_same_full_conormal_quadratic G' p' y s'
    _ = -(a ⬝ᵥ Q.mulVec a) := by rw [f,q]; exact (actualFilling_stationary_norm_pressure_transport C K Q a CK).2
    _ = _ := (actualFilling_true_pressure_same_full_conormal_quadratic G p x s).symm

/-- Under an actual stationary spatial change (in particular the
genuine signed reflection of the double) the slope of the pulled
height is its own differentiated slope, the full pressure is a
scalar, and the written spatial divergence changes by the exact
absolute Jacobian. The target used to compute a measure need not
be reflection invariant: the original physical flux is what is
transported. -/
theorem c30rTod5_the_original_height_pullback_preserves_the_true_pressure_and_transports_its_full_stationary_graph_divergence
    (G G' : Cov2) (r r' : SpaceModel→SpaceTimeModel) (h : SpatialCov2)
    (f u : SpaceModel→ℝ) (F : SpaceModel→SpaceModel) (O : Set SpaceModel) (x : SpaceModel)
    (Oo : IsOpen O) (X : x∈O) (fc : ContDiffOn ℝ 2 F O)
    (uf : ∀ y∈O,DifferentiableAt ℝ u (F y))
    (fu : EqOn f (u∘F) O)
    (space : ∀ y∈O,(actualAxisRepack (r (F y))).2=F y ∧ (actualAxisRepack (r' y)).2=y)
    (cross : ∀ y∈O,
      let J := actualSpatialJacobian F y
      let C := actualFillingStationaryBlock J
      G' (r' y)=C.transpose*(G (r (F y)))*C)
    (rank : ∀ y∈O,(actualSpatialJacobian F y).det≠0)
    (gI : ∀ y∈O,IsUnit (G (r (F y))).det)
    (s : ∀ y∈O,((G (r (F y)))⁻¹).transpose=(G (r (F y)))⁻¹)
    (s' : ∀ y∈O,((G' (r' y))⁻¹).transpose=(G' (r' y))⁻¹)
    (hp : ∀ y∈O,0<(h (F y)).det)
    (hcont : ContinuousAt (fun y=>(h y).det) (F x))
    (P : ∀ y∈O,0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope u) (r (F y)))
    (ud : ∀ i,DifferentiableAt ℝ
      (fun z=>stationaryGraphSpatialFlux G (actualGraphVerticalPhysicalSlope u) (r z) i) (F x)) :
    let A := fun z i=>stationaryGraphSpatialFlux G (actualGraphVerticalPhysicalSlope u) (r z) i
    let A' := fun z i=>stationaryGraphSpatialFlux G' (actualGraphVerticalPhysicalSlope f) (r' z) i
    stationaryGraphPressure G' (actualGraphVerticalPhysicalSlope f) (r' x)=
      stationaryGraphPressure G (actualGraphVerticalPhysicalSlope u) (r (F x)) ∧
    actualSpatialCoordinateDivergence A' x=
      |(fderiv ℝ F x).det| * actualSpatialCoordinateDivergence A (F x) := by
  intro A A'
  let p := actualGraphVerticalPhysicalSlope u
  let p' := actualGraphVerticalPhysicalSlope f
  let V := fun z=>actualFillingFixedDensityGraphCurrent G p (r z) (h z)
  have slot (w : SpaceModel→ℝ) (z : SpaceTimeModel) (i : Ix3) :
      actualGraphVerticalPhysicalSlope w z i=fderiv ℝ w (actualAxisRepack z).2 (endUnitAxis i) :=
    actualGraph_same_regraph_actual_slope_in_Appendix_axis w (actualAxisRepack z).2 i
  have Oevent : ∀ᶠ y in 𝓝 x,y∈O := Oo.mem_nhds X
  have slopes (y : SpaceModel) (Y : y∈O) :
      p' (r' y)=(actualSpatialJacobian F y).transpose.mulVec (p (r (F y))) := by
    have event : ∀ᶠ z in 𝓝 y,z∈O := Oo.mem_nhds Y
    have eq : f=ᶠ[𝓝 y](u∘F) := event.mono (fun z Z=>fu Z)
    have fs := (fc.contDiffAt (Oo.mem_nhds Y)).differentiableAt (by norm_num)
    funext i
    simp only [p,p',Matrix.mulVec,dotProduct,Matrix.transpose_apply,slot]
    change fderiv ℝ f (actualAxisRepack (r' y)).2 (endUnitAxis i)=
      ∑ j : Ix3,actualSpatialJacobian F y j i*
        fderiv ℝ u (actualAxisRepack (r (F y))).2 (endUnitAxis j)
    rw [(space y Y).1,(space y Y).2,eq.fderiv_eq]
    exact actual_spatial_chart_directional_chain F u y fs (uf y Y) i
  have pressure (y : SpaceModel) (Y : y∈O) :
      stationaryGraphPressure G' p' (r' y)=stationaryGraphPressure G p (r (F y)) :=
    c30rTod5_pressure_scalar_under_same_real_stationary_tangent_block G G' p p' (r (F y)) (r' y)
      (actualSpatialJacobian F y) (isUnit_iff_ne_zero.mpr (rank y Y)) (gI y Y)
      (s y Y) (s' y Y) (cross y Y) (slopes y Y)
  refine ⟨pressure x X,?_⟩
  let V' := actualNativeSpatialVectorPull F V
  let H := actualNativeSpatialMetricPull h F
  have h' (y : SpaceModel) (Y : y∈O) : 0<(H y).det := by
    change 0<((actualSpatialJacobian F y).transpose*h (F y)*actualSpatialJacobian F y).det
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    have eq :
        (actualSpatialJacobian F y).det*(h (F y)).det*(actualSpatialJacobian F y).det=
          (actualSpatialJacobian F y).det^2*(h (F y)).det := by ring
    rw [eq]
    exact mul_pos (sq_pos_of_ne_zero (rank y Y)) (hp y Y)
  have target (y : SpaceModel) (Y : y∈O) :
      actualNativeSpatialVolumeCurrent H V' y=A' y := by
    have E := actualFilling_stationary_fixed_density_graph_current_covariance G G' p p' (r (F y)) (r' y)
      (actualSpatialJacobian F y) (h (F y)) (H y) (isUnit_iff_ne_zero.mpr (rank y Y)) (gI y Y)
      (s y Y) (s' y Y) (hp y Y) (h' y Y) (P y Y) (cross y Y) rfl (slopes y Y)
    change actualHorizontalChartDensity H y • (V' y)=_
    change actualFillingFixedDensityGraphCurrent G' p' (r' y) (H y)=V' y at E
    rw [←E]
    funext i
    change Real.sqrt (H y).det*(stationaryGraphSpatialFlux G' p' (r' y) i/Real.sqrt (H y).det)=_
    field_simp [Real.sqrt_ne_zero'.mpr (h' y Y)]
    rfl
  have source : actualNativeSpatialVolumeCurrent h V=ᶠ[𝓝 (F x)] A := by
    have near : ∀ᶠ y in 𝓝 (F x),0<(h y).det :=
      hcont.eventually (Ioi_mem_nhds (hp x X))
    filter_upwards [near] with y Y
    funext i
    change Real.sqrt (h y).det*(stationaryGraphSpatialFlux G p (r y) i/Real.sqrt (h y).det)=_
    field_simp [Real.sqrt_ne_zero'.mpr Y]
    rfl
  have srcD (i : Ix3) : DifferentiableAt ℝ (fun z=>actualNativeSpatialVolumeCurrent h V z i) (F x) :=
    (ud i).congr_of_eventuallyEq (source.mono (fun _ E=>congrFun E i))
  have srcEq :
      actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent h V) (F x)=
        actualSpatialCoordinateDivergence A (F x) := by
    unfold actualSpatialCoordinateDivergence
    apply Finset.sum_congr rfl
    intro i _
    have E : (fun z=>actualNativeSpatialVolumeCurrent h V z i)=ᶠ[𝓝 (F x)](fun z=>A z i) :=
      source.mono (fun _ e=>congrFun e i)
    exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) E.fderiv_eq
  have tgtEq :
      actualSpatialCoordinateDivergence (actualNativeSpatialVolumeCurrent H V') x=
        actualSpatialCoordinateDivergence A' x := by
    unfold actualSpatialCoordinateDivergence
    apply Finset.sum_congr rfl
    intro i _
    have E : (fun z=>actualNativeSpatialVolumeCurrent H V' z i)=ᶠ[𝓝 x](fun z=>A' z i) :=
      Oevent.mono (fun z Z=>congrFun (target z Z) i)
    exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) E.fderiv_eq
  rw [←tgtEq,←srcEq]
  exact actual_native_physical_density_Divergence_rechart h F V x
    (fc.contDiffAt (Oo.mem_nhds X)) (rank x X) (Oevent.mono (fun y Y=>(hp y Y).le)) srcD

#print axioms c30rTod5_the_original_height_pullback_preserves_the_true_pressure_and_transports_its_full_stationary_graph_divergence
end
end EMClassification.Tod4
