import integration_tod3.RestActualMaximalStationaryAllLeaves
import integration_tod3.RestActualWrittenFoliationProducer

/-! Local C30R consumer of the actual original graph PDE. Written
original graph flux at its own physical points is pulled by its
actual height map. The translated leaves, actual normal, same
Einstein--Maxwell fields, and the admissible lapse PDE now refer
to that single original metric. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_original_maximal_foliation_produced_from_one_graph
    (g F : Cov2) (V U : Set SpaceTimeModel) (Vo : IsOpen V) (Uo : IsOpen U)
    (v : SpaceModel→ℝ) (vdom : Set SpaceModel) (vO : IsOpen vdom)
    (vC : ContDiffOn ℝ ∞ v vdom)
    (πU : MapsTo restActualGraphProjection U vdom)
    (ΦV : MapsTo (restActualGraphTimeShear v) U V)
    (τ : ℝ) (baseU : ∀ z∈U,restTimeWrittenSlice τ (restActualGraphProjection z)∈U)
    (stat : ∀ z∈U,g (restActualGraphTimeShear v z)=
      g (restActualGraphTimeShear v (restTimeWrittenSlice τ (restActualGraphProjection z))))
    (gC : ∀ i j,ContDiffOn ℝ ∞ (fun z=>g z i j) V)
    (FC : ∀ i j,ContDiffOn ℝ ∞ (fun z=>F z i j) V)
    (gSym : ∀ z,(g z).transpose=g z)
    (FA : ∀ z∈V,(F z).transpose= -F z) (gL : ∀ z∈V,(g z).det<0)
    (phys : ∀ z∈V,EinsteinMaxwellAt g F z)
    (spacelike : ∀ z∈U,∀ a : Ix3→ℝ,a≠0→
      0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock
        (actualCoordinatePull (restActualGraphTimeShear v) g) z) a)
    (residual : ∀ x : SpaceModel,restTimeWrittenSlice τ x∈U→
      (∑ i : Ix3,normCutSpatialPartial (fun y=>stationaryGraphSpatialFlux g
        (restMassActualOriginalWrittenSlope v)
        (restActualGraphTimeShear v (restTimeWrittenSlice τ y)) i) x i)=0) :
    ∃ W : RestActualOriginalMaximalFoliation U,
      W.metric=actualCoordinatePull (restActualGraphTimeShear v) g ∧
      W.lapse=restMassTrueGraphLapse W.metric ∧
      W.normal=restMassTrueGraphNormal W.metric ∧
      ∀ z∈U,EinsteinMaxwellAt W.metric (actualCoordinatePull (restActualGraphTimeShear v) F) z := by
  let Φ := restActualGraphTimeShear v
  let G := actualCoordinatePull Φ g
  let S := restTimeWrittenSlice τ
  let P := restActualGraphProjection
  have ΦC : ContDiffOn ℝ ∞ Φ U := (rest_actual_graph_time_shear_smooth v vdom vC).mono πU
  have dv (z : SpaceTimeModel) (hz : z∈U) : DifferentiableAt ℝ v (P z) :=
    ((vC (P z) (πU hz)).contDiffAt (vO.mem_nhds (πU hz))).differentiableAt (by simp)
  have J (z : SpaceTimeModel) (hz : z∈U) :
      actualChartJacobian Φ z=normRestStationaryShear (fun i=>normCutSpatialPartial v (P z) i) :=
    rest_actual_graph_time_shear_true_Jacobian v z (dv z hz)
  have jD (z : SpaceTimeModel) (hz : z∈U) : (actualChartJacobian Φ z).det=1 := by
    rw [J z hz,norm_rest_actual_shear_det]
  have js (z : SpaceTimeModel) (hz : z∈U) : IsUnit (actualChartJacobian Φ z).det := by
    rw [jD z hz]
    exact isUnit_one
  have gs (z : SpaceTimeModel) (hz : z∈U) : IsUnit (g (Φ z)).det :=
    isUnit_iff_ne_zero.mpr (gL _ (ΦV hz)).ne
  have C (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>G z i j) U :=
    actual_coordinatePull_smoothOn g Φ U V Uo ΦC ΦV gC i j
  have Sy (z : SpaceTimeModel) : (G z).transpose=G z := by
    unfold G actualCoordinatePull
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,gSym]
    simp only [mul_assoc]
  have L (z : SpaceTimeModel) (hz : z∈U) : (G z).det<0 :=
    actual_coordinatePull_negative_det g Φ z (gL _ (ΦV hz)) (js z hz)
  have H (z : SpaceTimeModel) (hz : z∈U) : 0<(restMassPhysicalSpatialBlock G z).det := by
    let h := restMassPhysicalSpatialBlock G z
    have hs (i j : Ix3) : h i j=h j i := congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A j.succ i.succ) (Sy z)
    obtain ⟨Y,Z⟩ := actual_spin_coframe_gram_positive h hs (spacelike z hz)
    change 0<h.det
    rw [←Y,Matrix.det_mul,Matrix.det_transpose]
    exact mul_pos Z Z
  have T (z : SpaceTimeModel) (hz : z∈U) : G z=G (S (P z)) := by
    have V : P (S (P z))=P z := rest_actual_graph_projection_slice τ (P z)
    unfold G actualCoordinatePull
    rw [J z hz,J (S (P z)) (baseU z hz),V]
    change _*g (Φ z)*_= _*g (Φ (S (P z)))*_
    rw [stat z hz]
  have R (x : SpaceModel) (hx : S x∈U) :
      (∑ i : Ix3,normCutSpatialPartial (fun y=>stationaryGraphSpatialFlux G 0 (S y) i) x i)=0 := by
    have hd (i : Ix3) :
        (fun y=>stationaryGraphSpatialFlux G 0 (S y) i)=ᶠ[𝓝 x](fun y=>stationaryGraphSpatialFlux g
          (restMassActualOriginalWrittenSlope v) (Φ (S y)) i) := by
      have o : IsOpen (S ⁻¹' U) := Uo.preimage (rest_true_time_slice_continuous τ)
      exact (o.eventually_mem hx).mono (fun y hy=>
        (rest_mass_actual_graph_shear_reads_original_maximal_flux g v (S y)
          (dv (S y) hy) (gs (S y) hy) (gSym (Φ (S y)))).2 i)
    exact (Finset.sum_congr rfl (fun i _=>congrArg
      (fun a : SpaceModel→L[ℝ]ℝ=>a (endUnitAxis i)) (hd i).fderiv_eq)).trans (residual x hx)
  have Max := rest_mass_actual_original_graph_maximal_residual_propagates_all_adjacent_leaves G U Uo τ
    C Sy L H baseU T R
  let W := restMassActualMaximalFoliationFromWrittenMetric G U Uo C Sy L spacelike Max
  refine ⟨W,rfl,rfl,rfl,?_⟩
  intro z hz
  have s (y : SpaceTimeModel) (hy : y∈U) : 0<(actualChartJacobian Φ y).det := by
    rw [jD y hy]
    exact zero_lt_one
  exact actual_EinsteinMaxwell_pull_written_chart g F Φ U V Uo Vo ΦC ΦV s gC FC gSym FA gL phys z hz

#print axioms rest_mass_actual_original_maximal_foliation_produced_from_one_graph
end
end EMClassification.Tod3.RestHarmonic
