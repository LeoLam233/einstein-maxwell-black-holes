import integration_tod3.RestActualNativeSameProductRechart
import integration_tod3.RestActualNativeSameClockNormal

/-! On an overlap of native charts of one original maximal
foliation, the true lapse and the true Jacobi source are the same
scalars. The derivative of the transition acts on the single normal. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

theorem rest_mass_actual_maximal_foliation_any_point_spatial_block_positive
    {U : Set SpaceTimeModel} (W : RestActualOriginalMaximalFoliation U) (z : SpaceTimeModel) (hz : z∈U) :
    0<(restMassPhysicalSpatialBlock W.metric z).det := by
  let x := restActualGraphProjection z
  have E : restTimeWrittenSlice (z 0) x=z := by
    unfold x
    rw [rest_mass_actual_harmonic_true_graph_projection_eq_spatial,
      rest_mass_actual_written_time_and_space_reconstitute_same_point]
  have P := W.spatialMetric_positive_det (z 0) x (E.symm ▸ hz)
  change 0<(restMassPhysicalSpatialBlock W.metric (restTimeWrittenSlice (z 0) x)).det at P
  rwa [E] at P

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)}

theorem rest_mass_actual_one_product_foliation_lapse_and_Jacobi_source_agree
    (W : ℝ×Y≃H.actualOutsideOpen) (a b : OpenPartialHomeomorph Y SpaceModel) (c : ℝ)
    (WC : ContMDiff (RModel.prod CutModel) STModel ∞ W)
    (aI : ContMDiffOn NativeSpaceModel CutModel ∞ a.symm a.target)
    (bC : ContMDiffOn CutModel NativeSpaceModel ∞ b b.source)
    (bI : ContMDiffOn NativeSpaceModel CutModel ∞ b.symm b.target)
    (P : RestActualOriginalMaximalFoliation (restActualGraphProjection ⁻¹' a.target))
    (Q : RestActualOriginalMaximalFoliation (restActualGraphProjection ⁻¹' b.target))
    (pG : EqOn P.metric
      (restMassActualNativeSpacetimeTensorPull (fun x=>(restMassActualProductChartRead W a c x).val) H.g)
      (restActualGraphProjection ⁻¹' a.target))
    (qG : EqOn Q.metric
      (restMassActualNativeSpacetimeTensorPull (fun x=>(restMassActualProductChartRead W b c x).val) H.g)
      (restActualGraphProjection ⁻¹' b.target))
    (pN : P.lapse=restMassTrueGraphLapse P.metric) (qN : Q.lapse=restMassTrueGraphLapse Q.metric)
    (pn : P.normal=restMassTrueGraphNormal P.metric) (qn : Q.normal=restMassTrueGraphNormal Q.metric)
    (x : SpaceTimeModel) (hx : x∈restMassActualNativeProductRechartDomain a b) :
    let f := restMassActualNativeProductRechart a b
    Q.lapse (f x)=P.lapse x ∧
      chartVectorDivergence Q.metric Q.acceleration (f x)=
        chartVectorDivergence P.metric P.acceleration x := by
  let f := restMassActualNativeProductRechart a b
  let U := restMassActualNativeProductRechartDomain a b
  let V := restActualGraphProjection ⁻¹' b.target
  let g := P.metric
  let h := Q.metric
  obtain ⟨Uo,Us,maps,fC,clock,_,same⟩ :=
    rest_mass_actual_true_product_rechart_clock_and_tensor W a b c WC aI bC bI
  have hG : EqOn P.metric (actualCoordinatePull f Q.metric) U := by
    intro z hz
    have p := pG (Us hz)
    have q := qG (maps hz)
    have v := same H.g hz
    have S := congrArg (fun A : Matrix Ix4 Ix4 ℝ=>(actualChartJacobian f z).transpose*A*
      actualChartJacobian f z) q
    exact p.trans (v.trans S.symm)
  have gC (i j : Ix4) : ContDiffOn ℝ ∞ (fun x=>g x i j) U := (P.metricC i j).mono Us
  have gD (z : SpaceTimeModel) (hz : z∈U) : (g z).det≠0 := (P.neg z (Us hz)).ne
  have hD (z : SpaceTimeModel) (hz : z∈V) : (h z).det≠0 := (Q.neg z hz).ne
  have compare (z : SpaceTimeModel) (hz : z∈U) :
      Q.lapse (f z)=P.lapse z ∧ Q.normal (f z)=fderiv ℝ f z (P.normal z) := by
    have fd := ((fC z hz).contDiffAt (Uo.mem_nhds hz)).differentiableAt (by simp)
    have sur := rest_mass_actual_lorentz_pull_forces_actual_coordinate_surjectivity h g f z fd
      (hG hz) (gD z hz)
    have ci (u v : SpaceTimeModel) :
        chartB h (f z) (fderiv ℝ f z u) (fderiv ℝ f z v)=chartB g z u v := by
      have E := (rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots f h z fd u v).symm
      simp only [chartB_eval] at E ⊢
      have hX : g z=actualCoordinatePull f h z := hG hz
      rw [hX]
      exact E
    have clockD := rest_mass_actual_first_slot_of_same_clock_jacobian f z fd
      (Filter.Eventually.of_forall clock)
    have Eq := rest_mass_actual_same_clock_normal_and_lapse_covary g h z (f z)
      (fderiv ℝ f z) sur ci clockD (P.connection z (Us hz)) (Q.connection _ (maps hz))
      (P.neg z (Us hz)) (Q.neg _ (maps hz))
      (rest_mass_actual_maximal_foliation_any_point_spatial_block_positive P z (Us hz))
      (rest_mass_actual_maximal_foliation_any_point_spatial_block_positive Q _ (maps hz))
    rw [pN,qN,pn,qn]
    exact Eq
  have force := rest_mass_actual_native_normal_accel_force_covaries g h f P.normal Q.normal U V Uo Q.O
    fC maps gC Q.metricC P.sym Q.sym gD hD hG
    (P.normalC.mono Us) Q.normalC (fun z hz=>(compare z hz).2) x hx
  exact ⟨(compare x hx).1,force.2⟩

#print axioms rest_mass_actual_maximal_foliation_any_point_spatial_block_positive
#print axioms rest_mass_actual_one_product_foliation_lapse_and_Jacobi_source_agree
end
end EMClassification.Tod3.RestHarmonic
