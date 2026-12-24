import C30RTod5TheActualWrittenOuterCapIsExactlyTheCartesianFlatModelPulledBackByItsOwnSignedPolarDifferentialR4
import C30RTod5TheActualThreeInstalledCapMetricsHaveTheSameLeadingNormalizedTimeRadiusAndScreenColumnsUsedForTheirPhysicalSwitchesR2
import C30RTod5TheTwoIdenticalOriginalCopiesAndTheActualModelPlateauxGiveTheSameReflectionR3
import C30RSeatEndsTheInstalledNonlinearADMAnnularCutoffCommutesExactlyWithItsGenuineTimeAndRatioCoframeEvenWithAngularDriftAndAnOverallMetricRescalingR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

private theorem outerFlatCartesianSlots (a:ℝ) (ap:0<a):
    let M:=c30rTod5ActualTimeSpatialBlock (-a^2) (1:Matrix Ix3 Ix3 ℝ)
    IsUnit M.det ∧ (M⁻¹) 0 0<0:=by
  intro M
  have sq:0<a^2:=sq_pos_of_pos ap
  have idp (v:Ix3→ℝ)(V:v≠0):0<spinPhysicalQuadratic (1:Matrix Ix3 Ix3 ℝ) v:=by
    classical
    have hn : ∃ i,v i≠0 := by
      by_contra! h
      exact V (funext h)
    obtain ⟨i,I⟩:=hn
    have eq:spinPhysicalQuadratic (1:Matrix Ix3 Ix3 ℝ) v=∑ k:Ix3,v k^2:=by
      unfold spinPhysicalQuadratic
      apply Finset.sum_congr rfl
      intro k _
      simp [Matrix.one_apply,pow_two,ite_mul,mul_ite]
    rw [eq]
    exact (sq_pos_of_ne_zero I).trans_le (Finset.single_le_sum (fun k _=>sq_nonneg (v k)) (Finset.mem_univ i))
  have v := c30rTod5_positive_ADM_collar_slots_supply_the_original_tensor_its_exact_Lorentz_frame
    (a^2) (1:Matrix Ix3 Ix3 ℝ) 0 0 sq Matrix.transpose_one idp
  have rr:actualFillingADMShiftMatrix M 0 0=M:=by
    have z:rankTerm (fun _ : Ix4=>(0:ℝ)) actualFillingADMTimeCovector=0:=by
      ext i j
      simp [rankTerm_slot]
    simp only [actualFillingADMShiftMatrix,actualRankMetric,actualRankA,zero_mul,one_smul,div_one,z,
      add_zero,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
  change (actualFillingADMShiftMatrix M 0 0).det<0∧
    (actualFillingADMShiftMatrix M 0 0).transpose=actualFillingADMShiftMatrix M 0 0∧
    ((actualFillingADMShiftMatrix M 0 0)⁻¹) 0 0= -1/(a^2)∧_ at v
  rw [rr] at v
  refine ⟨isUnit_iff_ne_zero.mpr (ne_of_lt v.1),?_⟩
  rw [v.2.2.1]
  exact div_neg_of_neg_of_pos (by norm_num) sq

/-- The actual raw and flat endpoint matrices meet in the same
genuine signed polar differential. The interpolation is nonlinear in
these matrices: transport its lapse-square, spatial Gram and shift
together, without replacing the switch by a full-tensor convex mix. -/
theorem c30rTod5_the_real_installed_outer_switch_is_timelike_in_its_unrotated_clock_after_its_identical_signed_polar_change
    {K I U Lab:Type*}[TopologicalSpace K]{d:K→ℝ}{S:Set ℝ}
    {C:ActualPhysicalDoubleChartCover d I SpaceModel}
    (F:C30RTod5PhysicalRawAndModelSource C S U Lab)
    (a:ℝ)(ap:0<a)(i:U)(l:Lab)(kind:F.kind i=.switch l)(x:ActualFillingDouble d)
    (G₀:Matrix Ix4 Ix4 ℝ)(J:Matrix Ix3 Ix3 ℝ)(gp:G₀.det<0)(gt:(G₀⁻¹) 0 0<0):
    let Z:=F.signedPhysicalSeed.wholeGenuineFamily
    let y:=(C.chart (F.home i)) x
    let M₀:=c30rTod5ActualTimeSpatialBlock (-a^2) (1:Matrix Ix3 Ix3 ℝ)
    let E:=actualFillingStationaryBlock J
    x∈F.room i →
    F.G i 1 y=E.transpose*G₀*E →
    F.M i 1 y=E.transpose*M₀*E →
    actualFillingPair4 (c30rTod5GenuineNativeTemporalCutoff G₀ M₀ (F.cut i y)) (eAxis 0) (eAxis 0)<0 →
    actualFillingPair4 (Z.actualTensor 1 (F.home i) y) (eAxis 0) (eAxis 0)<0:=by
  intro Z y M₀ E xs raw cap ht
  have hr:(F.kind i).hasRaw:=by rw [kind];trivial
  have neg:(F.G i 1 y).det<0:=(F.rawFrame i hr 1 F.s1 x xs).1
  have Ej:IsUnit E.det:=isUnit_iff_ne_zero.mpr (by
    intro nope
    apply ne_of_lt neg
    rw [raw,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,nope,zero_mul,mul_zero])
  have M:=outerFlatCartesianSlots a ap
  have f:=EMClassification.C30RSeatEnds.the_full_nonlinear_ADM_cutoff_of_the_actual_two_physical_rim_tensors_is_exactly_the_cutoff_in_the_same_scaled_foliated_chart
    G₀ M₀ E 1 (F.cut i y) one_ne_zero (isUnit_iff_ne_zero.mpr (ne_of_lt gp)) M.1 Ej gt M.2 rfl (fun _=>rfl)
  have orig:=F.actual_physical_filling_reads_its_written_home 1 F.s1 i x xs
  change Z.actualTensor 1 (F.home i) y=F.tensor i 1 y at orig
  rw [orig]
  unfold C30RTod5PhysicalRawAndModelSource.tensor
  rw [kind,raw,cap,f]
  have tang:actualFillingHeightMatrixApply E (eAxis 0)=eAxis 0:=by
    apply PiLp.ext
    intro i
    rw [show (actualFillingHeightMatrixApply E (eAxis 0)) i=(E.mulVec (fun j=>(eAxis 0) j)) i from rfl]
    rw [Matrix.mulVec, dotProduct,Fin.sum_univ_succ]
    cases i using Fin.cases <;> simp [E,actualFillingStationaryBlock,eAxis]
  rw [actualFilling_matrix_pair_same_congruence,tang]
  exact ht

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_real_installed_outer_switch_is_timelike_in_its_unrotated_clock_after_its_identical_signed_polar_change
