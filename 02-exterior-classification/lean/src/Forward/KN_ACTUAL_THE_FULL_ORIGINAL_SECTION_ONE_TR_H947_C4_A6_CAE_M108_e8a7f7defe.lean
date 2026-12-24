import TOD2_FORWARD_KN_ACTUAL_RAISING_THE_ORIGINAL_STATIONARY_COVECTOR_AND_CONTRACTING_THE_REAL_HORIZONTAL_CURVATURE_ON_THE_SAME_SECTION_GIVES_ONE_IN_H3A111CA9C7_M98
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
variable {M Y:Type*} [TopologicalSpace M] [TopologicalSpace Y] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  {A:ActualSpatialMetricAtlas Y} {D:Set M}

theorem kn_actual_native_true_stationary_covectors_and_two_forms_smooth_in_their_own_centered_original_charts_are_smooth_on_every_full_spatial_chart_by_their_genuine_overlap_Jacobians
    (P:RestActualNativeSection A D) (B:MetricField M) (b:(x:M)→TVec x→L[ℝ]ℝ)
    (o:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (cent:∀q i j,ContDiffAt ℝ ∞ (fun z=>P.nativeForm B q z i j) (A.chart q q))
    (one:∀q i,ContDiffAt ℝ ∞ (fun z=>knActualNativeSectionOneForm P b q z i) (A.chart q q)):
    (∀p i j,ContDiffOn ℝ ∞ (fun z=>P.nativeForm B p z i j) (A.chart p).target) ∧
      ∀p i,ContDiffOn ℝ ∞ (fun z=>knActualNativeSectionOneForm P b p z i) (A.chart p).target:=by
  have localPaid(p:Y) (y:SpaceModel) (hy:y∈(A.chart p).target):
      (∀i j,ContDiffAt ℝ ∞ (fun z=>P.nativeForm B p z i j) y) ∧
      ∀i,ContDiffAt ℝ ∞ (fun z=>knActualNativeSectionOneForm P b p z i) y:=by
    let q:=(A.chart p).symm y
    let U:=A.spinOverlap p q
    let f:=A.transition p q
    let J:=actualSpatialJacobian f
    have hyU:y∈U:=⟨hy,A.memSource q⟩
    have near:(U:Set SpaceModel)∈𝓝 y:=U.isOpen.mem_nhds hyU
    have fc:ContDiffAt ℝ ∞ f y:=((o p q) y hyU).contDiffAt near
    have jacSmooth (a b:Ix3):ContDiffAt ℝ ∞ (fun z=>J z a b) y:=by
      let pr:SpaceModel→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) a
      have oneJet:ContDiffAt ℝ ∞ (fun z=>(fderiv ℝ f z) (endUnitAxis b)) y:=(fc.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
      have r:ContDiffAt ℝ ∞ (fun z=>pr ((fderiv ℝ f z) (endUnitAxis b))) y:=pr.contDiff.contDiffAt.comp y oneJet
      apply r.congr_of_eventuallyEq
      exact Filter.Eventually.of_forall (fun z=>(actual_spatial_transfer_axis (fderiv ℝ f z) a b))
    have T(i j:Ix3):ContDiffAt ℝ ∞ (fun z=>P.nativeForm B q (f z) i j) y:=by
      have atImage:ContDiffAt ℝ ∞ (fun z=>P.nativeForm B q z i j) (f y):=cent q i j
      exact atImage.comp y fc
    have t(i:Ix3):ContDiffAt ℝ ∞ (fun z=>knActualNativeSectionOneForm P b q (f z) i) y:=by
      have atImage:ContDiffAt ℝ ∞ (fun z=>knActualNativeSectionOneForm P b q z i) (f y):=one q i
      exact atImage.comp y fc
    have tr(z:SpaceModel) (hz:z∈U):
        P.nativeForm B p z=(J z).transpose*P.nativeForm B q (f z)*J z ∧
          knActualNativeSectionOneForm P b p z=(J z).transpose *ᵥ knActualNativeSectionOneForm P b q (f z):=by
      let w:=(A.chart p).symm z
      have hw:w∈(A.chart p).source∩(A.chart q).source:=⟨(A.chart p).map_target hz.1,hz.2⟩
      have inv:A.chart p w=z:=(A.chart p).right_inv hz.1
      have s:=P.form_overlap B p q w hw
      have t':=kn_actual_the_pull_of_any_spacetime_covector_to_the_same_real_spatial_section_transforms_in_all_its_true_native_one_form_slots_by_the_same_original_chart_jacobian P b p q w hw
      rw [inv] at s t'
      exact ⟨s,t'⟩
    constructor
    · intro i j
      have sm:ContDiffAt ℝ ∞ (fun z=>((J z).transpose*P.nativeForm B q (f z)*J z) i j) y:=by
        simp only [Matrix.mul_apply,Matrix.transpose_apply]
        exact ContDiffAt.sum (fun k _=>(ContDiffAt.sum (fun l _=>(jacSmooth l i).mul (T l k))).mul (jacSmooth k j))
      apply sm.congr_of_eventuallyEq
      filter_upwards [near] with z hz
      exact congrArg (fun m:SpinRealMatrix=>m i j) (tr z hz).1
    · intro i
      have sm:ContDiffAt ℝ ∞ (fun z=>((J z).transpose *ᵥ knActualNativeSectionOneForm P b q (f z)) i) y:=by
        change ContDiffAt ℝ ∞ (fun z=>∑j:Ix3,J z j i*knActualNativeSectionOneForm P b q (f z) j) y
        exact ContDiffAt.sum (fun j _=>(jacSmooth j i).mul (t j))
      apply sm.congr_of_eventuallyEq
      filter_upwards [near] with z hz
      exact congrFun (tr z hz).2 i
  exact ⟨fun p i j y hy=>((localPaid p y hy).1 i j).contDiffWithinAt,
    fun p i y hy=>((localPaid p y hy).2 i).contDiffWithinAt⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_native_true_stationary_covectors_and_two_forms_smooth_in_their_own_centered_original_charts_are_smooth_on_every_full_spatial_chart_by_their_genuine_overlap_Jacobians
