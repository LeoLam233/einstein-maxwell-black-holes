import C30RSeatEndsTheWholeSeparatedMixedFiniteEdgeHasOneSmoothPositiveAngularMetricReadFromTheRealOrdinaryCutAndItsOwnRealBifurcationOriginsR5
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Differentiate the original physical equality only on the open room in
which BOTH marked endpoints occur. This is the material-corner case: the
distinguished cut can move away even when both preferred origins are in
one genuine chart. The assertion is on an open set in time AND angle. -/
theorem NativeMixedMetricRoom.a_room_whose_anchor_is_transported_by_the_original_stationary_flow_pays_the_true_joint_smooth_and_two_slot_isometry_germ
    {H:ClassificationInput (M:=M) (S:=S)}{E:Type*}[TopologicalSpace E][ChartedSpace RealAnglePlane E]
    [IsManifold 𝓘(ℝ,RealAnglePlane) ∞ E]
    (A:NativeMixedMetricRoom H E)(p:E)(center:p∈A.chart.source)(native:A.chart=chartAt RealAnglePlane p)
    (P:ℝ→E→E)(joint:Continuous (fun a:ℝ×E=>P a.1 a.2))(id0:∀x,P 0 x=x)
    (γ:(x:E)→RealAnglePlane→L[ℝ]RealAnglePlane→L[ℝ]ℝ)
    (price:∀x∈A.chart.source,∀u v,γ x u v=A.gram (A.chart x)
      (mfderiv 𝓘(ℝ,RealAnglePlane) 𝓘(ℝ,RealAnglePlane) A.chart x u)
      (mfderiv 𝓘(ℝ,RealAnglePlane) 𝓘(ℝ,RealAnglePlane) A.chart x v))
    (material:∀s x,x∈A.chart.source→P s x∈A.chart.source→A.anchor (P s x)=H.flow.eval s (A.anchor x)):
    let I:=𝓘(ℝ,RealAnglePlane);let L:=fun a:ℝ×E=>P a.1 a.2
    ∀ᶠ a:ℝ×E in 𝓝 ((0:ℝ),p),ContMDiffAt (RModel.prod I) I ∞ L a ∧ ∀u v:TangentSpace I a.2,
      γ (L a) (mfderiv I I (P a.1) a.2 u) (mfderiv I I (P a.1) a.2 v)=γ a.2 u v:=by
  intro I L
  let D:=A.chart
  let j:=A.write∘D
  let G:=fun a:ℝ×E=>H.flow.eval a.1 (j a.2)
  have cs(x:E)(hx:x∈D.source):ContMDiffAt I I ∞ D x:=by
    have eq : D = chartAt RealAnglePlane p := native
    have co : ContMDiffOn I I ∞ D D.source := by rw [eq]; exact contMDiffOn_chart (I:=I) (x:=p)
    exact co.contMDiffAt (D.open_source.mem_nhds hx)
  have bs(y:RealAnglePlane)(hy:y∈D.target):ContMDiffAt I I ∞ D.symm y:=by
    have eq : D = chartAt RealAnglePlane p := native
    have co : ContMDiffOn I I ∞ D.symm D.target := by rw [eq]; exact contMDiffOn_chart_symm (I:=I) (x:=p)
    exact co.contMDiffAt (D.open_target.mem_nhds hy)
  have js(x:E)(hx:x∈D.source):ContMDiffAt I STModel ∞ j x:=(A.smooth _ (D.map_source hx)).comp x (cs x hx)
  have jEq(x:E)(hx:x∈D.source):j x=A.anchor x:=A.writeAt x hx
  have μ(x:E)(hx:x∈D.source)(v w:RealAnglePlane):γ x v w=H.g (j x)
      (mfderiv I STModel j x v) (mfderiv I STModel j x w):=by
    have k:=(A.smooth _ (D.map_source hx)).mdifferentiableAt (by simp)
    have l:=(cs x hx).mdifferentiableAt (by simp)
    have du:=mfderiv_comp_apply (I:=I) (I':=I) (I'':=STModel) x k l (v:TangentSpace I x)
    have dw:=mfderiv_comp_apply (I:=I) (I':=I) (I'':=STModel) x k l (w:TangentSpace I x)
    exact (price x hx v w).trans (congrArg₂ (fun a b:SpaceTimeModel=>H.g (j x) a b) du.symm dw.symm)
  let O:Set (ℝ×E):={a|a.2∈D.source ∧ L a∈D.source}
  have op:IsOpen O:=(D.open_source.preimage continuous_snd).inter (D.open_source.preimage joint)
  have ini:((0:ℝ),p)∈O:=⟨center,Eq.mpr (congrArg (fun x:E=>x∈D.source) (id0 p)) center⟩
  have phys(a:ℝ×E)(h:a∈O):j (L a)=G a:=(jEq _ h.2).trans ((material a.1 a.2 h.1 h.2).trans (congrArg (H.flow.eval a.1) (jEq _ h.1).symm))
  have jsL(a:ℝ×E)(h:a∈O):ContMDiffAt (RModel.prod I) I ∞ L a:=by
    have reg:ContMDiffAt (RModel.prod I) STModel ∞ G a:=H.flow_smooth.contMDiffAt.comp a
      (contMDiffAt_fst.prodMk ((js _ h.1).comp a contMDiffAt_snd))
    have readAt:ContMDiffAt STModel I ∞ A.read (G a):=((jEq _ h.2).symm.trans (phys a h)) ▸ (A.readAt _ h.2).2
    have xy:D (L a)=A.read (G a):=(A.readAt _ h.2).1.trans (congrArg A.read ((jEq _ h.2).symm.trans (phys a h)))
    have g:L=ᶠ[𝓝 a] D.symm∘(A.read∘G):=by
      filter_upwards [op.eventually_mem h] with z zO
      have x:D (L z)=A.read (G z):=(A.readAt _ zO.2).1.trans (congrArg A.read ((jEq _ zO.2).symm.trans (phys z zO)))
      exact (D.left_inv zO.2).symm.trans (congrArg D.symm x)
    exact ((show ContMDiffAt I I ∞ D.symm (A.read (G a)) from xy ▸ bs _ (D.map_source h.2)).comp a (readAt.comp a reg)).congr_of_eventuallyEq g
  filter_upwards [op.eventually_mem ini] with a ao
  refine ⟨jsL a ao,?_⟩
  let t:=a.1;let x:=a.2
  have ix:ContMDiffAt I (RModel.prod I) ∞ (fun z:E=>(t,z)) x:=contMDiffAt_const.prodMk contMDiffAt_id
  have ps:MDifferentiableAt I I (P t) x:=((jsL a ao).comp x ix).mdifferentiableAt (by simp)
  have fs:MDifferentiableAt STModel STModel (H.flow.eval t) (j x):=(H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
  have ij:=ix.continuousAt.tendsto
  have eg:j∘P t=ᶠ[𝓝 x](H.flow.eval t)∘j:=(ij.eventually (op.mem_nhds ao)).mono (fun z hz=>phys (t,z) hz)
  have diff(u:RealAnglePlane):mfderiv I STModel j (L a) (mfderiv I I (P t) x u)=H.framePush t (j x) (mfderiv I STModel j x u):=by
    have m:=congrArg (fun C:RealAnglePlane→L[ℝ]SpaceTimeModel=>C u) (eg.mfderiv_eq (I:=I) (I':=STModel))
    exact (mfderiv_comp_apply x ((js _ ao.2).mdifferentiableAt (by simp)) ps (u:TangentSpace I x)).symm.trans
      (m.trans (mfderiv_comp_apply x fs ((js _ ao.1).mdifferentiableAt (by simp)) (u:TangentSpace I x)))
  intro u v
  let U : RealAnglePlane →L[ℝ] RealAnglePlane := mfderiv I I (P t) x
  let du := (mfderiv I STModel j x) u
  let dv := (mfderiv I STModel j x) v
  have lhs := μ (L a) ao.2 (U u) (U v)
  have rhs := μ x ao.1 u v
  have cols := congrArg₂ (fun a₁ b₁:SpaceTimeModel=>H.g (j (L a)) a₁ b₁) (diff u) (diff v)
  have ev : j (L a)=H.flow.eval t (j x) := phys a ao
  have mv:=congrArg (fun p:M=>H.g p (H.framePush t (j x) du) (H.framePush t (j x) dv)) ev
  exact lhs.trans (cols.trans (mv.trans (((H.metric_stationary t).2 (j x) du dv).symm.trans rhs.symm)))

/-- Applied to the angular chart at an actual double mark, both writers
always use the true transported origin b, even for nearby marks whose own
cut event is ordinary. The time law is four-dimensional, not a presumed
isometry of an already chosen smooth metric on the two-dimensional edge. -/
theorem at_every_material_corner_of_the_true_mixed_edge_the_original_physical_motion_is_locally_jointly_smooth_and_preserves_the_entire_glued_angular_metric
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k U b}(dyn:NativeMixedLabelDynamics R P k U b)
    (equiv:∀v:U,∀s,∀w:U,w.val=P s v.val→b w=H.originalDoubleKillingLabel s (b v))
    [ChartedSpace RealAnglePlane (edgeOf R.sectionSet)][IsManifold 𝓘(ℝ,RealAnglePlane) ∞ (edgeOf R.sectionSet)]
    (A:NativeMixedMetricRoom H (edgeOf R.sectionSet))(p:edgeOf R.sectionSet)(atp:p∈A.chart.source)
    (native:A.chart=chartAt RealAnglePlane p)(inside:A.chart.source⊆U)
    (origin:A.anchor=fun v:edgeOf R.sectionSet=>if h:v∈U then (b ⟨v,h⟩).val.point else v.val.point)
    (γ:(x:edgeOf R.sectionSet)→RealAnglePlane→L[ℝ]RealAnglePlane→L[ℝ]ℝ)
    (price:∀x∈A.chart.source,∀u v,γ x u v=A.gram (A.chart x)
      (mfderiv 𝓘(ℝ,RealAnglePlane) 𝓘(ℝ,RealAnglePlane) A.chart x u)
      (mfderiv 𝓘(ℝ,RealAnglePlane) 𝓘(ℝ,RealAnglePlane) A.chart x v)):
    let I:=𝓘(ℝ,RealAnglePlane);let L:=fun a:ℝ×edgeOf R.sectionSet=>P a.1 a.2
    ∀ᶠ a in 𝓝 ((0:ℝ),p),ContMDiffAt (RModel.prod I) I ∞ L a ∧ ∀u v:TangentSpace I a.2,
      γ (L a) (mfderiv I I (P a.1) a.2 u) (mfderiv I I (P a.1) a.2 v)=γ a.2 u v:=by
  classical
  apply A.a_room_whose_anchor_is_transported_by_the_original_stationary_flow_pays_the_true_joint_smooth_and_two_slot_isometry_germ p atp native P dyn.motion dyn.zero γ price
  intro s x xA pxA
  let a:U:=⟨x,inside xA⟩;let v:U:=⟨P s x,inside pxA⟩
  obtain ⟨_,_,_,proj⟩:=H.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow
  have eq:=congrArg (fun n:H.originalPhysicalSeparatedDoubleSurface=>n.val.point) (equiv a s v rfl)
  have base : A.anchor x=(b a).val.point := by rw [origin]; exact dif_pos (inside xA)
  have post : A.anchor (P s x)=(b v).val.point := by rw [origin]; exact dif_pos (inside pxA)
  exact post.trans (eq.trans ((proj s (b a)).trans (congrArg (H.flow.eval s) base.symm)))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.at_every_material_corner_of_the_true_mixed_edge_the_original_physical_motion_is_locally_jointly_smooth_and_preserves_the_entire_glued_angular_metric
