import TOD4_TOD5_GRAPH_ACTUAL_THE_ORIGINAL_STATIONARY_DIAGONAL_IS_AN_EXACT_NORMALIZED_ZERO_ON_THE_SAME_FILLED_PHYSICAL_ATLAS_R4
import C30RTod5TheActualUnweightedCartesianWeakTestAndItsPositiveGraphPressureCarryExactlyTheSameNativeHeightAndVolumeInTheExtraPhysicalAnnulus

/-! The actual centered pressure in the fixed filling is a scalar in its
unchanged stationary time. An extra genuine harmonic chart of the same
point reads exactly that pressure, without an assumed comparison measure,
a second graph, a second normal, or a field equation in the new chart. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.SpinClifford Tod3.SpinWeak Tod3.ChartCovariance Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B]

private theorem actual_time_preserving_pressure_pair
    (G G' : Cov2) (z z' : SpaceTimeModel) (p p' : GraphSlopeField)
    (J : Matrix Ix3 Ix3 ℝ) (jr : IsUnit J.det) (gd : IsUnit (G z).det)
    (gs : ((G z)⁻¹).transpose=(G z)⁻¹)
    (met : G' z'=(actualFillingStationaryBlock J).transpose*G z*actualFillingStationaryBlock J)
    (slope : p' z'=J.transpose.mulVec (p z)) :
    stationaryGraphPressure G' p' z'=stationaryGraphPressure G p z := by
  let C := actualFillingStationaryBlock J
  let K := actualFillingStationaryBlock J⁻¹
  let A := (G z)⁻¹
  let a := actualFillingTimeGraphConormal (p z)
  let b := actualFillingTimeGraphConormal (p' z')
  have ck : C*K=1 := by
    change actualFillingStationaryBlock J*actualFillingStationaryBlock J⁻¹=1
    rw [actualFilling_stationary_block_product,Matrix.mul_nonsing_inv _ jr,actualFilling_stationary_block_one]
  have col : b=C.transpose.mulVec a := by
    change actualFillingTimeGraphConormal (p' z')=_
    rw [slope,actualFilling_stationary_block_conormal_pull_same]
  have gi : (G' z')⁻¹=K*A*K.transpose := by
    rw [met]
    exact actualFilling_stationary_written_inverse_pull J (G z) jr gd
  have ss : ((G' z')⁻¹).transpose=(G' z')⁻¹ := by
    rw [gi,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,show A.transpose=A from gs]
    exact (Matrix.mul_assoc _ _ _).symm
  calc
    _ = -(b ⬝ᵥ ((G' z')⁻¹ *ᵥ b)) := actualFilling_true_pressure_same_full_conormal_quadratic G' p' z' ss
    _ = -(a ⬝ᵥ (A *ᵥ a)) := by rw [col,gi]; exact (actualFilling_stationary_norm_pressure_transport C K A a ck).2
    _ = _ := (actualFilling_true_pressure_same_full_conormal_quadratic G p z gs).symm

theorem c30rTod2_the_same_time_preserving_harmonic_chart_reads_the_exact_centered_native_pressure_of_its_actual_filled_graph
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (u : B→ℝ) (p : B) (e : OpenPartialHomeomorph B SpaceModel) (pe : p∈e.source)
    (G : Matrix Ix4 Ix4 ℝ) :
    let j := A.chart p
    let z := actualFillingNativeADMRead p (j p)
    let F := j∘e.symm
    let J := actualSpatialTransferMatrix (fderiv ℝ F (e p))
    let T := actualFillingStationaryBlock J
    DifferentiableAt ℝ (u∘j.symm) (j p) →
    DifferentiableAt ℝ F (e p) → IsUnit J.det →
    G=T.transpose*(D.metricAt s p z)*T →
    stationaryGraphPressure (fun _=>G)
      (fun _ i=>fderiv ℝ (u∘e.symm) (e p) (endUnitAxis i)) 0=
      actualFillingCenteredNativePressure A D s p (u∘j.symm) := by
  intro j z F J T hd fd jd met
  let U := u∘j.symm
  let h := u∘e.symm
  let V : GraphSlopeField := fun w i=>chartDirectional (endUnitAxis i) U (actualAxisRepack w).2
  let W : GraphSlopeField := fun _ i=>fderiv ℝ h (e p) (endUnitAxis i)
  have S : p∈j.source := A.memSource p
  have Y : j p∈j.target := j.map_source S
  have fy : F (e p)=j p := congrArg j (e.left_inv pe)
  have ud : DifferentiableAt ℝ U (F (e p)) := fy.symm ▸ hd
  have near : ∀ᶠ y in 𝓝 (e p),y∈e.target∩e.symm ⁻¹' j.source := by
    refine (e.continuousOn_symm.isOpen_inter_preimage e.open_target j.open_source).eventually_mem
      ⟨e.map_source pe,?_⟩
    change e.symm (e p)∈j.source
    rw [e.left_inv pe]
    exact S
  have germ : h=ᶠ[𝓝 (e p)] (U∘F) := by
    filter_upwards [near] with y Y
    change u (e.symm y)=u (j.symm (j (e.symm y)))
    rw [j.left_inv Y.2]
  have old (i : Ix3) : V z i=fderiv ℝ U (F (e p)) (endUnitAxis i) := by
    rw [fy]
    change chartDirectional (endUnitAxis i) U
      (actualAxisRepack (actualAxisRepack.symm (0,j p))).2=_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have v : W 0=J.transpose.mulVec (V z) := by
    funext i
    change fderiv ℝ h (e p) (endUnitAxis i)=∑j : Ix3,J j i*V z j
    rw [germ.fderiv_eq,(ud.hasFDerivAt.comp (e p) fd.hasFDerivAt).fderiv]
    change fderiv ℝ U (F (e p)) ((fderiv ℝ F (e p)) (endUnitAxis i))=_
    conv_lhs => rw [←sum_smul_endUnitAxis ((fderiv ℝ F (e p)) (endUnitAxis i))]
    simp only [map_sum,map_smul,smul_eq_mul,J,actual_spatial_transfer_axis,old]
  have ds := actualFilling_native_ADM_metric_same_negative_and_symmetric D s p (j p) Y
  change stationaryGraphPressure (fun _=>G) W 0=stationaryGraphPressure (D.metricAt s p) V z
  exact actual_time_preserving_pressure_pair (D.metricAt s p) (fun _=>G) z 0 V W J jd
    (isUnit_iff_ne_zero.mpr ds.1.ne) ds.2 met v

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_time_preserving_harmonic_chart_reads_the_exact_centered_native_pressure_of_its_actual_filled_graph

