import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_METRIC_IS_THE_UNIT_DETERMINANT_SHEAR_OF_ITS_OWN_MEASURED_LAPSE_AND_SPATIAL_BLOCK_ON_EVERY_ROTATING_WINDOW_M40
import TOD2_NORM_ORIGINAL_GLOBAL_KILLING_SKEW_R2
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_four_inverse_metric_rows_of_a_genuine_chart_determine_a_physical_metric_dual_of_its_original_scalar_with_exactly_the_same_signed_squared_length
    {M:Type*} [TopologicalSpace M] [ChartedSpace E M]
    (g:MetricField M) (P:M→ℝ) (K:OpenPartialHomeomorph E M) (y:E) (hy:y∈K.source)
    (kd:MDifferentiableAt STModel STModel K y) (idiff:MDifferentiableAt STModel STModel K.symm (K y))
    (q:E→ℝ) (h:q=ᶠ[𝓝 y](P∘K)) (qd:DifferentiableAt ℝ q y)
    (G:Cov2) (ug:IsUnit (G y).det) (sy:(G y).transpose=G y)
    (slots:∀i j,G y i j=g (K y) (mfderiv STModel STModel K y (eAxis i)) (mfderiv STModel STModel K y (eAxis j))):
    MDifferentiableAt STModel RModel P (K y) ∧
    ∃w:TVec (K y),(∀v,mfderiv STModel RModel P (K y) v=g (K y) w v) ∧
      g (K y) w w=frameTwoEval (G y)⁻¹ (chartPartial q y) (chartPartial q y):=by
  let J:E→L[ℝ]TVec (K y):=mfderiv STModel STModel K y
  let I:TVec (K y)→L[ℝ]E:=mfderiv STModel STModel K.symm (K y)
  have back:K.symm (K y)=y:=K.left_inv hy
  have ht:K y∈K.target:=K.map_source hy
  have ct:Tendsto K.symm (𝓝 (K y)) (𝓝 y):=by simpa only [back] using idiff.continuousAt.tendsto
  have orig:P=ᶠ[𝓝 (K y)](q∘K.symm):=by
    filter_upwards [K.open_target.eventually_mem ht,ct.eventually h] with z hz hzq
    change P z=q (K.symm z)
    exact (hzq.trans (congrArg P (K.right_inv hz))).symm
  have qm:MDifferentiableAt STModel RModel q (K.symm (K y)):=back.symm ▸ qd.mdifferentiableAt
  have pd:MDifferentiableAt STModel RModel P (K y):=(qm.comp (K y) idiff).congr_of_eventuallyEq orig
  have loc:(K∘K.symm)=ᶠ[𝓝 (K y)]id:= (K.open_target.eventually_mem ht).mono (fun z hz=>K.right_inv hz)
  have invj:=loc.mfderiv_eq (I:=STModel) (I':=STModel)
  have kd':MDifferentiableAt STModel STModel K (K.symm (K y)):=back.symm ▸ kd
  rw [mfderiv_comp (K y) kd' idiff,back,mfderiv_id] at invj
  have onto:Surjective J:=fun v=>⟨I v,congrArg (fun m:TVec (K y)→L[ℝ]TVec (K y)=>m v) invj⟩
  have d:=h.mfderiv_eq (I:=STModel) (I':=RModel)
  rw [mfderiv_comp y pd kd,mfderiv_eq_fderiv] at d
  let Q:TVec (K y)→L[ℝ]ℝ:=mfderiv STModel RModel P (K y)
  let a:=chartPartial q y
  let u:=WithLp.toLp 2 ((G y)⁻¹ *ᵥ a)
  have rep (v:E):Q (J v)=a ⬝ᵥ v.ofLp:=by
    have dx:fderiv ℝ q y v=Q (J v):=congrArg (fun m:E→L[ℝ]ℝ=>m v) d
    apply dx.symm.trans
    conv_lhs => rw [←sum_smul_eAxis v]
    change fderiv ℝ q y (∑i:Ix4,v i • eAxis i)=∑i:Ix4,a i*v i
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
  have gram (v z:E):g (K y) (J v) (J z)=frameTwoEval (G y) v.ofLp z.ofLp:=by
    let GG:ChartBilinear:=g (K y)
    let JJ:E→L[ℝ]E:=J
    let B:ChartBilinear:=GG.bilinearComp JJ JJ
    have eq:=norm_chartB_eq_bilinear_from_same_axes G y v z B slots
    exact eq.symm.trans (kn_actual_original_frame_matrix_on_real_coordinate_vectors_equals_the_continuous_tensor_on_the_same_vectors G y v.ofLp z.ofLp).symm
  have raises (v:E):frameTwoEval (G y) u.ofLp v.ofLp=a ⬝ᵥ v.ofLp:=by
    change ((G y)⁻¹ *ᵥ a) ⬝ᵥ (G y *ᵥ v.ofLp)=_
    rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,sy,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ ug,Matrix.one_mulVec]
  refine ⟨pd,J u,?_,?_⟩
  · intro v
    obtain ⟨z,rfl⟩:=onto v
    exact (rep z).trans ((raises z).symm.trans (gram u z).symm)
  · rw [gram,raises]
    rfl

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_four_inverse_metric_rows_of_a_genuine_chart_determine_a_physical_metric_dual_of_its_original_scalar_with_exactly_the_same_signed_squared_length
