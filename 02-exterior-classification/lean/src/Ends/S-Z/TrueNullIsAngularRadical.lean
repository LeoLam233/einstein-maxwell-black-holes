import C30RSeatEndsWrittenPhysicalLaunch
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_COVECTOR_OF_A_REAL_NULL_FRONTIER_ORBIT_EQUALS_A_NONZERO_MULTIPLE_OF_THE_ACTUAL_SMOOTH_SHEET_HEIGHT_DIFFERENTIAL
import TOD6_OTHER_END_ACTUAL_EVERY_REAL_ORDINARY_HORIZON_POINT_IS_ON_THE_TRUE_DOC_FRONTIER_WITHOUT_AN_OLD_LAMBDA_PREMISE
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- At a genuine ordinary event the `g`-dual of the measured native light
mark kills the derivative of *every* smooth surface germ that actually
lands in the visible horizon. The two objects need not come from the same
preselected leaf chart. This is the mixed radial/angular row at the actual
C30R initial cut, including an observer normalization varying along it. -/
theorem an_actual_intrinsic_ordinary_light_mark_annihilates_the_true_tangent_of_every_genuine_surface_germ_in_that_same_visible_horizon
    {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
    {X:Type*}[TopologicalSpace X][ChartedSpace V X][IsManifold 𝓘(ℝ,V) ∞ X]
    (H:ClassificationInput (M:=M) (S:=S))(q:X→M)(x:X)
    (qs:ContMDiffAt 𝓘(ℝ,V) STModel 1 q x)(front:∀ᶠ y in 𝓝 x,q y∈H.Hplus)
    (k:TVec (q x))(mark:H.trueOrientedOrdinaryHorizonVelocity (q x) k)
    (W:TVec (q x)):
    ∀v:TangentSpace 𝓘(ℝ,V) x,H.g (q x) k (mfderiv 𝓘(ℝ,V) STModel q x v)=0 ∧
      H.g (q x) (horizonObserverNormalize (H.g (q x)) k W) (mfderiv 𝓘(ℝ,V) STModel q x v)=0:=by
  let I:=𝓘(ℝ,V);let p:=q x;let e:=extChartAt STModel p
  have ord:p∈H.Hplus:=front.self_of_nhds
  obtain ⟨a,ha,hap⟩:=ord.2
  have O:IsOpen {y:M|Chronological H.g H.timeDirection a y}:=
    chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous H.timelike_direction a
  obtain ⟨k0,neg,c,c0,cc,ch,cd⟩:=mark
  have ct:Tendsto c (𝓝 0) (𝓝 p):=by simpa only [p,←c0] using cc.tendsto
  have fr:∀ᶠ t in 𝓝 (0:ℝ),c t∈frontier H.outside:=by
    filter_upwards [ct.eventually (O.mem_nhds hap),ch] with t h d
    exact H.other_end_actual_original_visible_future_horizon_is_in_the_true_DOC_frontier_without_an_old_cut_label _ d ⟨a,ha,h⟩
  obtain ⟨Z,D,bReg,b,_,eq⟩:=H.other_end_actual_original_null_orbit_covector_is_proportional_to_the_original_smooth_sheet_differential p ord.1 ord.2 k _ k0 neg.ne c c0 cc fr cd
  let h:=horizonActualGraphDefining D.b
  let j:=fun z:SpaceTimeModel=>D.L.symm (z-e p)
  have je:j (e p)=0:=by simp [j]
  have jd:HasFDerivAt j D.L.symm.toContinuousLinearMap (e p):=by
    exact D.L.symm.toContinuousLinearMap.hasFDerivAt.comp (e p) ((hasFDerivAt_id (e p)).sub_const (e p)) |>.congr_fderiv (by ext z; rfl)
  have hf:HasFDerivAt (h∘j) ((fderiv ℝ h 0).comp D.L.symm.toContinuousLinearMap) (e p):=
    (show HasFDerivAt h (fderiv ℝ h 0) (j (e p)) by rw [je];exact (bReg.differentiableAt (by decide)).hasFDerivAt).comp (e p) jd
  have es:ContMDiffAt STModel STModel ∞ e p:=contMDiffAt_extChartAt' (mem_chart_source _ _)
  have w:MDifferentiableAt I STModel (e∘q) x:=(es.mdifferentiableAt (by decide)).comp x (qs.mdifferentiableAt (by decide))
  have norm:(h∘j)∘(e∘q)=ᶠ[𝓝 x](fun _=>0):=by
    filter_upwards [qs.continuousAt.tendsto.eventually (H.other_end_actual_true_DOC_frontier_reads_as_zero_on_every_original_ordinary_graph_near_its_center D),front] with y de ho
    exact de (H.other_end_actual_original_visible_future_horizon_is_in_the_true_DOC_frontier_without_an_old_cut_label _ ho.1 ho.2)
  intro v
  have z:=DFunLike.congr_fun (norm.mfderiv_eq (I:=I) (I':=RModel)) v
  have smooth:MDifferentiableAt STModel RModel (h∘j) (e p):=mdifferentiableAt_iff_differentiableAt.mpr hf.differentiableAt
  rw [mfderiv_comp x smooth w,mfderiv_const,mfderiv_eq_fderiv] at z
  have hf':fderiv ℝ (h∘j) ((e∘q) x)=(fderiv ℝ h 0).comp D.L.symm.toContinuousLinearMap:=hf.fderiv
  rw [hf'] at z
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply,map_zero] at z
  have read:=mfderiv_comp_apply x (es.mdifferentiableAt (by decide)) (qs.mdifferentiableAt (by decide)) v
  change mfderiv I STModel (e∘q) x v=chartForward p p (mfderiv I STModel q x v) at read
  change fderiv ℝ h 0 (D.L.symm (mfderiv I STModel (e∘q) x v))=0 at z
  rw [read] at z
  have g0:H.g p k (mfderiv I STModel q x v)=0:=(eq _).trans (by rw [z,mul_zero])
  refine ⟨g0,?_⟩
  let c₀:ℝ:=(-1)/H.g p k W
  change H.g p (c₀ • k) (mfderiv I STModel q x v)=0
  rw [(H.g p).map_smul c₀ k]
  change c₀ • H.g p k (mfderiv I STModel q x v)=0
  rw [g0,smul_zero]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_actual_intrinsic_ordinary_light_mark_annihilates_the_true_tangent_of_every_genuine_surface_germ_in_that_same_visible_horizon
