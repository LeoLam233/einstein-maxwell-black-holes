import C30RSeatEndsStationaryMaterialGaussianRoom
import C30RSeatEndsGenuineAllTimeTransverseExponential
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- The intrinsic clock sheet already pays all written normal regularity
needed for its true all-time uniform physical exponential. In particular
no scalar vector-field norm or coordinate bound in a fictitious global
angular trivialization appears in the hypotheses. -/
theorem the_true_compact_native_clock_and_its_own_time_angle_metric_pay_a_single_uniform_positive_radius_for_every_genuine_physical_stationary_time_and_angle
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C][CompactSpace C]
    (H:ClassificationInput (M:=M) (S:=S))(P:StationaryFlow C)(V:ℝ×C→M)
    (γ:C→(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ)(N:(w:ℝ×C)→TVec (V w)):
    let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let D:=fun w=>mfderiv A STModel V w
    let Λ:=fun (r:ℝ) (w:ℝ×C)=>(V w,r • N w);let J:=fun (r:ℝ) (w:ℝ×C)=>H.actualExpBase (Λ r w)
    ContMDiff A STModel ∞ V→(∀w,Injective (D w))→
    (∀w,∀a b:ℝ×(ℝ×ℝ),H.g (V w) (D w a) (D w b)=γ w.2 a.2 b.2)→
    (∀u v,v≠0→0<γ u v v)→(∀w,H.g (V w) (D w (1,0)) (H.timeDirection (V w))<0)→
    (∀w,H.g (V w) (D w (1,0)) (N w)=1 ∧ (∀a:ℝ×ℝ,H.g (V w) (D w (0,a)) (N w)=0) ∧ H.g (V w) (N w) (N w)=0)→
    (∀s w,H.stationaryPhase s (V w,N w)=(V (w.1+s,P.eval s w.2),N (w.1+s,P.eval s w.2)))→
    ∃δ:ℝ,0<δ ∧ ∀r∈Ioo (-δ) δ,∀w:ℝ×C,
      H.Flight 1 (Λ r w) (H.actualExpPhase (Λ r w)) ∧
      (∀s,H.actualExpPhase (Λ r (w.1+s,P.eval s w.2))=H.stationaryPhase s (H.actualExpPhase (Λ r w))) ∧
      (∀s,J r (w.1+s,P.eval s w.2)=H.flow.eval s (J r w)) ∧
      velocity (fun s:ℝ=>J r (w.1+s,P.eval s w.2)) 0=H.T (J r w) ∧
      ∀s,∀u v:TVec (J r w),
        let L:=mfderiv STModel STModel (H.flow.eval s) (J r w)
        H.g (J r (w.1+s,P.eval s w.2)) (L u) (L v)=H.g (J r w) u v ∧
        H.F (J r (w.1+s,P.eval s w.2)) (L u) (L v)=H.F (J r w) u v:=by
  intro I A D Λ J smooth rank metric pos future n eq
  apply the_compact_true_clock_level_and_its_own_equivariant_outward_normals_have_one_common_two_sided_original_spacetime_exponential_on_the_whole_unbounded_material_sheet H P V N eq
  intro y
  let e:=chartAt (ℝ×ℝ) y;let x:ℝ×(ℝ×ℝ):=(0,e y)
  let j:=fun z:ℝ×(ℝ×ℝ)=>(z.1,e.symm z.2)
  let p:=V (j x)
  have ey:y∈e.source:=mem_chart_source _ _
  have id:j x=((0:ℝ),y):=Prod.ext rfl (e.left_inv ey)
  have h:p=V (0,y):=congrArg V id
  have R:=original_material_time_and_screen_give_a_real_local_inverse_and_the_exact_Gaussian_null_row_of_the_same_stationarily_transported_physical_exponential H V γ N 0 y smooth rank metric pos future n
  have Nsm:ContinuousAt (fun z:ℝ×(ℝ×ℝ)=>chartForward p (V (j z)) (N (j z))) x:=R.1.self_of_nhds.continuousAt
  let emb:=fun a:C=>((0:ℝ),e a)
  have et:ContinuousAt emb y:=continuousAt_const.prodMk (e.continuousAt ey)
  have actual:ContinuousAt (fun b:C=>V (0,b)) y:=smooth.continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have cp:V (0,y)∈(extChartAt STModel p).source:=h ▸ mem_extChartAt_source (I:=STModel) p
  have ambient:ContMDiffAt STModel STModel ∞ (extChartAt STModel p) (V (0,y)):=contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using cp)
  refine ⟨p,cp,actual,ContinuousAt.comp (g:=(extChartAt STModel p)) (f:=fun b:C=>V (0,b)) (x:=y) ambient.continuousAt actual,?_⟩
  have comp:ContinuousAt ((fun z:ℝ×(ℝ×ℝ)=>chartForward p (V (j z)) (N (j z))) ∘ emb) y:=
    ContinuousAt.comp (g:=fun z:ℝ×(ℝ×ℝ)=>chartForward p (V (j z)) (N (j z))) (f:=emb) (x:=y) Nsm et
  apply comp.congr
  filter_upwards [e.open_source.mem_nhds ey] with a ha
  have own:j (emb a)=((0:ℝ),a):=Prod.ext rfl (e.left_inv ha)
  exact congrArg (fun w:ℝ×C=>chartForward p (V w) (N w)) own
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_compact_native_clock_and_its_own_time_angle_metric_pay_a_single_uniform_positive_radius_for_every_genuine_physical_stationary_time_and_angle
