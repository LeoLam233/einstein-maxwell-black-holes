import C30RSeatEndsGenuineAllTimeTransverseExponential
import C30RSeatEndsTransverseEquivariance
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

def PhysicalRegularAt (X:E→M)(x:E):Prop:=
  ContMDiffAt 𝓘(ℝ,E) STModel ∞ X x ∧ Injective (mfderiv 𝓘(ℝ,E) STModel X x)

def PhysicalPullbackAt (K:MetricField M)(X:E→M)(x u v:E):ℝ:=
  K (X x) (mfderiv 𝓘(ℝ,E) STModel X x u) (mfderiv 𝓘(ℝ,E) STModel X x v)

private theorem regular_physical_chart_goes_forward_under_a_genuine_stationary_period
    (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(d:E)(s:ℝ)(x:E)
    (state:∀ᶠ z in 𝓝 x,X (z+d)=H.flow.eval s (X z))(hx:PhysicalRegularAt X x):
    PhysicalRegularAt X (x+d) ∧ ∀u v:E,
       PhysicalPullbackAt H.g X (x+d) u v=PhysicalPullbackAt H.g X x u v ∧
       PhysicalPullbackAt H.F X (x+d) u v=PhysicalPullbackAt H.F X x u v:=by
  let I:=𝓘(ℝ,E)
  let φ:=H.flow.eval s;let ψ:=H.flow.eval (-s)
  let f:=fun y:E=>y+d;let b:=fun y:E=>y-d
  have fm:ContMDiff I I ∞ f:=contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const)
  have bm:ContMDiff I I ∞ b:=contMDiff_iff_contDiff.mpr (contDiff_id.sub contDiff_const)
  have fs:ContMDiff STModel STModel ∞ φ:=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have bs:ContMDiff STModel STModel ∞ ψ:=H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have co:ψ∘φ=id:=by
    funext y;change H.flow.eval (-s) (H.flow.eval s y)=y
    rw [←H.flow.add,neg_add_cancel,H.flow.zero]
  have b0:b (x+d)=x:=add_sub_cancel_right _ _
  have near:Tendsto b (𝓝 (x+d)) (𝓝 x):=by simpa only [b0] using bm.continuous.tendsto (x+d)
  have undo:∀ᶠ z in 𝓝 (x+d), X z=(φ∘X∘b) z:=by
    filter_upwards [near.eventually state] with z hz
    change X ((z-d)+d)=φ (X (z-d)) at hz;simpa using hz
  have xm:ContMDiffAt I STModel ∞ X (x+d):=by
    have xc:ContMDiffAt I STModel ∞ X (b (x+d)):=b0.symm ▸ hx.1
    exact ((fs _).comp (x+d) (xc.comp (x+d) (bm _))).congr_of_eventuallyEq undo
  let L:=mfderiv STModel STModel φ (X x)
  have Li:Injective L:=by
    have m:=mfderiv_comp (X x) (bs.mdifferentiable (by decide) _) (fs.mdifferentiable (by decide) _)
    rw [co,mfderiv_id] at m
    have bck(u:SpaceTimeModel):mfderiv STModel STModel ψ (φ (X x)) (L u)=u:=(DFunLike.congr_fun m u).symm
    intro v w e;exact (bck v).symm.trans ((congrArg _ e).trans (bck w))
  have hs:(X∘f)=ᶠ[𝓝 x](φ∘X):=state
  have fd:mfderiv I I f x=ContinuousLinearMap.id ℝ E:=by
    rw [mfderiv_eq_fderiv];exact ((hasFDerivAt_id (𝕜:=ℝ) x).add_const d).fderiv
  have same:=hs.mfderiv_eq (I:=I) (I':=STModel)
  rw [mfderiv_comp x (xm.mdifferentiableAt (by decide)) (fm.mdifferentiable (by decide) x),
    mfderiv_comp x (fs.mdifferentiable (by decide) _) (hx.1.mdifferentiableAt (by decide)),fd] at same
  have col(u:E):mfderiv I STModel X (x+d) u=L (mfderiv I STModel X x u):=DFunLike.congr_fun same u
  refine ⟨⟨xm,?_⟩,?_⟩
  · intro u v e
    apply hx.2;apply Li;exact (col u).symm.trans (e.trans (col v))
  · intro u v
    change H.g (X (x+d)) _ _=_ ∧ H.F (X (x+d)) _ _=_
    rw [col,col,state.self_of_nhds]
    exact ⟨((H.metric_stationary s).2 (X x) _ _).symm,((H.field_stationary s).2 (X x) _ _).symm⟩

/-- No diffeomorphism or Jacobian of the S1 recut is postulated. The
fixed-time translation has derivative IDENTITY on its native four real
source coordinates, while the two spacetime differentials are the genuine
stationary map and its inverse. The tensor statements concern the original
two physical fields at every occupied source coordinate. -/
theorem a_physical_written_period_preserves_smooth_full_rank_in_both_directions_and_at_each_regular_point_preserves_the_genuine_metric_and_Maxwell_rows
    (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(d:E)(s:ℝ)(x:E)
    (state:∀ᶠ z in 𝓝 x,X (z+d)=H.flow.eval s (X z)):
    (PhysicalRegularAt X (x+d) ↔ PhysicalRegularAt X x) ∧
    (PhysicalRegularAt X x→∀u v:E,PhysicalPullbackAt H.g X (x+d) u v=PhysicalPullbackAt H.g X x u v ∧
         PhysicalPullbackAt H.F X (x+d) u v=PhysicalPullbackAt H.F X x u v):=by
  have fw:=regular_physical_chart_goes_forward_under_a_genuine_stationary_period H X d s x state
  refine ⟨⟨?_,fun h=>(fw h).1⟩,fun h=>(fw h).2⟩
  intro h
  let b:=fun z:E=>z-d
  have bc:Continuous b:=continuous_id.sub continuous_const
  have at0:b (x+d)=x:=add_sub_cancel_right _ _
  have near:Tendsto b (𝓝 (x+d)) (𝓝 x):=by simpa only [at0] using bc.tendsto (x+d)
  have rev:∀ᶠ z in 𝓝 (x+d),X (z+(-d))=H.flow.eval (-s) (X z):=by
    filter_upwards [near.eventually state] with z hz
    change X ((z-d)+d)=H.flow.eval s (X (z-d)) at hz
    rw [sub_add_cancel] at hz
    rw [←sub_eq_add_neg,hz,←H.flow.add,neg_add_cancel,H.flow.zero]
  simpa using (regular_physical_chart_goes_forward_under_a_genuine_stationary_period H X (-d) (-s) (x+d) rev h).1

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_physical_written_period_preserves_smooth_full_rank_in_both_directions_and_at_each_regular_point_preserves_the_genuine_metric_and_Maxwell_rows
