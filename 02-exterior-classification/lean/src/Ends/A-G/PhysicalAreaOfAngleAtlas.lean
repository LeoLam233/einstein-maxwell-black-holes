import C30RSeatEndsProductAngleArea
import C30RSeatEndsOnePhysicalAngularMotion
import TOD6_OTHER_END_ACTUAL_THE_TRUE_PULLBACK_OF_THE_ORIGINAL_SPACETIME_METRIC_TO_ANY_SINGLE_ACTUAL_SMOOTH_SECTION_HAS_ALL_ITS_PHYSICAL_BILINEAR_COEFFICIENTS_SMOOTH_ON_A_COMMON_NATIVE_OPEN_NEIGHBORHOOD_R2
import NULL_AREA_PROJECTED_DET_REGULARITY
open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Construct the area atlas from one physical immersion, with no independent
angular-volume or change-of-variables assumption. In particular any actual
isometry of the physical screen acts by the Jacobian law of this very atlas. -/
theorem a_genuine_smooth_physical_screen_with_its_native_local_angular_parameters_has_its_own_two_metric_area_atlas_and_every_angular_isometry_preserves_that_same_atlas
    {X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X]
    [MeasurableSpace X][BorelSpace X]
    (H:ClassificationInput (M:=M) (S:=S))(q:X→M)(qs:ContMDiff 𝓘(ℝ,ℝ×ℝ) STModel ∞ q)
    (e:X→OpenPartialHomeomorph X LabelPlane)(ce:∀x,x∈(e x).source)
    (sm:∀i,ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,LabelPlane) ∞ (e i) (e i).source)
    (rev:∀i,ContMDiffOn 𝓘(ℝ,LabelPlane) 𝓘(ℝ,ℝ×ℝ) ∞ (e i).symm (e i).target):
    let I:=𝓘(ℝ,ℝ×ℝ);let K:=𝓘(ℝ,LabelPlane); let γ:=H.actualOrdinarySectionForm q
    ∃A:ActualOriginalAngleMetricAtlas X,A.chart=e ∧
      (∀i y,A.metric i y=spherePairMatrix (E:=SpaceTimeModel) (H.g (q ((e i).symm y))) (mfderiv K STModel (q∘(e i).symm) y)) ∧
      ∀P:X≃ₜX,ContMDiff I I ∞ P→
        (∀x (u v:TangentSpace I x),γ (P x) (mfderiv I I P x u) (mfderiv I I P x v)=γ x u v)→A.Isometry P:=by
  intro I K γ
  let Q:=fun i:X=>q∘(e i).symm
  let D:=fun (i:X)(y:LabelPlane)=>mfderiv K STModel (Q i) y
  let G:=fun (i:X)(y:LabelPlane)=>spherePairMatrix (E:=SpaceTimeModel) (H.g (Q i y)) (D i y)
  have wb(i:X)(y:LabelPlane)(hy:y∈(e i).target):ContMDiffAt K I ∞ (e i).symm y:=
    (rev i).contMDiffAt ((e i).open_target.mem_nhds hy)
  have wd(i:X)(y:LabelPlane)(hy:y∈(e i).target):ContMDiffAt K STModel ∞ (Q i) y:=
    qs.contMDiffAt.comp y (wb i y hy)
  have price(i:X):ContinuousOn (fun y=>Real.sqrt |(G i y).det|) (e i).target:=by
    intro y hy
    have oc:∀ᶠ z in 𝓝 y,ContMDiffAt K STModel ∞ (Q i) z:=by
      filter_upwards [(e i).open_target.mem_nhds hy] with z hz;exact wd i z hz
    have rows:=(H.the_true_bilinear_pullback_of_the_original_metric_to_a_genuine_common_open_smooth_section_is_smooth_to_every_order_on_one_actual_neighborhood_simultaneously_for_all_native_vector_slots (Q i) y oc).self_of_nhds
    have det:=nullArea_matrix_det_contDiffAt (n:=∞) (G i) (x:=y) (fun j k=>rows (labelAxis j) (labelAxis k))
    exact (Real.continuous_sqrt.continuousAt.comp det.continuousAt.abs).continuousWithinAt
  have trans(P:X→X)(Ps:ContMDiff I I ∞ P)
      (geo:∀x (u v:TangentSpace I x),γ (P x) (mfderiv I I P x u) (mfderiv I I P x v)=γ x u v)
      (i j:X)(z:LabelPlane)(zt:z∈(e i).target)(src:P ((e i).symm z)∈(e j).source):
      let τ:LabelPlane→LabelPlane:=(e j)∘P∘(e i).symm
      DifferentiableAt ℝ τ z ∧ G i z=(sphereTransitionMatrix (fderiv ℝ τ z)).transpose * G j (τ z) * sphereTransitionMatrix (fderiv ℝ τ z):=by
    intro τ
    let x:=(e i).symm z
    have ri:=wb i z zt
    have g:ContMDiffAt K I ∞ (P∘(e i).symm) z:=Ps.contMDiffAt.comp z ri
    have sj:ContMDiffAt I K ∞ (e j) (P x):=(sm j).contMDiffAt ((e j).open_source.mem_nhds src)
    have st:ContMDiffAt K K ∞ τ z:=sj.comp z g
    have dt:DifferentiableAt ℝ τ z:=(contMDiffAt_iff_contDiffAt.mp st).differentiableAt (by decide)
    have near:∀ᶠ y in 𝓝 z,P ((e i).symm y)∈(e j).source:=g.continuousAt.preimage_mem_nhds ((e j).open_source.mem_nhds src)
    have val:(e j).symm (τ z)=P x:=(e j).left_inv src
    have jT:τ z∈(e j).target:=(e j).map_source src
    have re:(Q j)∘τ=ᶠ[𝓝 z]q∘(P∘(e i).symm):=near.mono (fun y h=>congrArg q ((e j).left_inv h))
    have orig(w:LabelPlane):D i z w=mfderiv I STModel q x (mfderiv K I (e i).symm z w):=
      mfderiv_comp_apply z (qs.mdifferentiable (by decide) x) (ri.mdifferentiableAt (by decide)) w
    have jac(w:LabelPlane):D j (τ z) (fderiv ℝ τ z w)=mfderiv I STModel q (P x) (mfderiv I I P x (mfderiv K I (e i).symm z w)):=by
      have aa:=mfderiv_comp_apply z ((wd j _ jT).mdifferentiableAt (by decide)) (st.mdifferentiableAt (by decide)) w
      rw [mfderiv_eq_fderiv] at aa
      have bb:=mfderiv_comp_apply z (qs.mdifferentiable (by decide) (P x)) (g.mdifferentiableAt (by decide)) w
      have cc:=mfderiv_comp_apply z (Ps.mdifferentiable (by decide) x) (ri.mdifferentiableAt (by decide)) w
      exact aa.symm.trans ((DFunLike.congr_fun (re.mfderiv_eq (I:=K) (I':=STModel)) w).trans (bb.trans (congrArg (mfderiv I STModel q (P x)) cc)))
    refine ⟨dt,?_⟩
    change spherePairMatrix (E:=SpaceTimeModel) _ (D i z)=(sphereTransitionMatrix _).transpose * spherePairMatrix (E:=SpaceTimeModel) _ (D j (τ z)) * _
    rw [←spherePairMatrix_comp (E:=SpaceTimeModel) (H.g (Q j (τ z))) (D j (τ z)) (fderiv ℝ τ z)]
    ext a b
    change H.g (q x) (D i z (labelAxis a)) (D i z (labelAxis b)) =
      H.g (q ((e j).symm (τ z))) (D j (τ z) (fderiv ℝ τ z (labelAxis a))) (D j (τ z) (fderiv ℝ τ z (labelAxis b)))
    rw [orig,orig,jac,jac,val]
    exact (geo x _ _).symm
  let A : ActualOriginalAngleMetricAtlas X :=
    { chart := e
      centered := ce
      metric := G
      densityContinuous := price
      overlap := by
        intro i j z zt zs
        exact trans id contMDiff_id (fun x u v=>by simp only [mfderiv_id,ContinuousLinearMap.id_apply,id_eq]) i j z zt zs }
  exact ⟨A,rfl,fun _ _=>rfl,fun P Ps geo i j z zt src=>trans P Ps geo i j z zt src⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_genuine_smooth_physical_screen_with_its_native_local_angular_parameters_has_its_own_two_metric_area_atlas_and_every_angular_isometry_preserves_that_same_atlas
