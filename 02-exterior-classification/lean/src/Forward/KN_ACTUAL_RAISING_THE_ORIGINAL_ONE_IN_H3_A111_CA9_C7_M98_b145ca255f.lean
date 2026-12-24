import TOD2_FORWARD_KN_ACTUAL_THE_RESTRICTION_OF_AN_ACTUAL_SPACETIME_COVECTOR_TO_EACH_REAL_SECTION_HAS_THE_ORDINARY_COVECTOR_TRANSITION_IN_EVERY_PAIR_OF_NATIVE_REGULAR_CHARTS_M97
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M Y:Type*} [TopologicalSpace M] [TopologicalSpace Y] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ∞ M] {A:ActualSpatialMetricAtlas Y} {D:Set M}

def knActualPhysicalRaisedSectionCurvatureOnShift (P:RestActualNativeSection A D) (Ω:MetricField M)
    (b:(x:M)→TVec x→L[ℝ]ℝ) (p:Y) (y:SpaceModel):SpaceModel:=
  let a:=(A.metric p y)⁻¹
  let X:=a *ᵥ knActualNativeSectionOneForm P b p y
  WithLp.toLp 2 (a *ᵥ ((P.nativeForm Ω p y) *ᵥ X))

theorem kn_actual_the_twice_raised_original_section_curvature_and_the_original_stationary_covector_glue_to_one_genuine_smooth_metric_atlas_field_with_its_true_intrinsic_divergence
    (P:RestActualNativeSection A D) (Ω:MetricField M) (b:(x:M)→TVec x→L[ℝ]ℝ)
    (sΩ:∀p i j,ContDiffOn ℝ ∞ (fun z=>P.nativeForm Ω p z i j) (A.chart p).target)
    (sb:∀p i,ContDiffOn ℝ ∞ (fun z=>knActualNativeSectionOneForm P b p z i) (A.chart p).target)
    (overlapRegular:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym:∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y):
    let V:=knActualPhysicalRaisedSectionCurvatureOnShift P Ω b
    ∃W:RestActualSpatialDivergenceField A,W.vector=V ∧ ∀p,W.divergence p=restActualWrittenVectorDivergence A V p (A.chart p p):=by
  intro V
  have smooth(p:Y):ContDiffOn ℝ ∞ (V p) (A.chart p).target:=by
    let U:=(A.chart p).target
    have co(i j:Ix3):ContDiffOn ℝ ∞ (fun z=>(A.metric p z)⁻¹ i j) U:=
      actualMatrix_inverse_coefficient_contDiffOn U (A.metric p) (A.metricSmooth p) (fun z hz=>(A.metricPositive p z hz).ne') i j
    have c(i:Ix3):ContDiffOn ℝ ∞ (fun z=>(V p z) i) U:=by
      change ContDiffOn ℝ ∞ (fun z=>∑j:Ix3,(A.metric p z)⁻¹ i j*(∑k:Ix3,P.nativeForm Ω p z j k*(∑l:Ix3,(A.metric p z)⁻¹ k l*knActualNativeSectionOneForm P b p z l))) U
      exact ContDiffOn.sum (fun j _=>(co i j).mul (ContDiffOn.sum (fun k _=>(sΩ p j k).mul (ContDiffOn.sum (fun l _=>(co k l).mul (sb p l))))))
    rw [show V p=(fun y=>∑i:Ix3,V p y i • endUnitAxis i) from funext (fun y=>(sum_smul_endUnitAxis (V p y)).symm)]
    exact ContDiffOn.sum (fun i _=>(c i).smul contDiffOn_const)
  have changes(p q x:Y) (hx:x∈(A.chart p).source∩(A.chart q).source):
      fderiv ℝ (A.transition p q) (A.chart p x) (V p (A.chart p x))=V q (A.chart q x):=by
    let y:=A.chart p x
    let z:=A.chart q x
    let hp:=A.metric p y
    let hq:=A.metric q z
    let J:=actualSpatialJacobian (A.transition p q) y
    have gram:hp=J.transpose*hq*J:=by
      have g:=A.metricTransition p q x hx
      change hp=J.transpose*A.metric q (A.transition p q y)*J at g
      rwa [A.transition_reads hx.1] at g
    have ju:IsUnit J.det:=by
      apply isUnit_iff_ne_zero.mpr
      intro h
      have d:=congrArg Matrix.det gram
      rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,h,zero_mul,zero_mul] at d
      exact (A.metricPositive p y ((A.chart p).map_source hx.1)).ne' d
    have hu:IsUnit hq.det:=isUnit_iff_ne_zero.mpr (A.metricPositive q z ((A.chart q).map_source hx.2)).ne'
    let Xp:=hp⁻¹ *ᵥ knActualNativeSectionOneForm P b p y
    let Xq:=hq⁻¹ *ᵥ knActualNativeSectionOneForm P b q z
    have shift:J *ᵥ Xp=Xq:=by
      unfold Xp Xq
      rw [kn_actual_the_pull_of_any_spacetime_covector_to_the_same_real_spatial_section_transforms_in_all_its_true_native_one_form_slots_by_the_same_original_chart_jacobian P b p q x hx]
      exact rest_mass_spatial_raising_same_Gram_recharts hq hp J hu ju gram _
    have cv:(P.nativeForm Ω p y) *ᵥ Xp=J.transpose *ᵥ ((P.nativeForm Ω q z) *ᵥ Xq):=by
      rw [P.form_overlap Ω p q x hx,←shift]
      simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
      rfl
    have zr:J *ᵥ (fun i=>V p y i)=fun i=>V q z i:=by
      change J *ᵥ (hp⁻¹ *ᵥ ((P.nativeForm Ω p y) *ᵥ Xp))=hq⁻¹ *ᵥ ((P.nativeForm Ω q z) *ᵥ Xq)
      rw [cv]
      exact rest_mass_spatial_raising_same_Gram_recharts hq hp J hu ju gram _
    apply PiLp.ext
    intro i
    exact (congrFun (actual_spatial_transfer_vector (fderiv ℝ (A.transition p q) y) (V p y)) i).symm.trans (congrFun zr i)
  exact ⟨restActualDivergenceField_of_physical_vector V smooth changes overlapRegular sym,rfl,fun _=>rfl⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_twice_raised_original_section_curvature_and_the_original_stationary_covector_glue_to_one_genuine_smooth_metric_atlas_field_with_its_true_intrinsic_divergence
