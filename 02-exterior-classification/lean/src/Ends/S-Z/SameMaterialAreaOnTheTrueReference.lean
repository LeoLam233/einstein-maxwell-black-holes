import C30RSeatEndsPureComponentChartCharge
import C30RSeatEndsGenuineOrientedTimeSheet
open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Compute the angular action on the *given* material sheet, not a second
existential choice. Differentiating the actual spacetime isometry between
the time-zero and time-s material embeddings cancels the time columns. -/
theorem angular_isometry_on_the_true_material_reference_is_forced_by_the_actual_stationary_motion_and_its_exact_spacetime_pullback
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C]
    (H:ClassificationInput (M:=M) (S:=S))(q:C→M)(P:StationaryFlow C)(s:ℝ→ℝ)(u:C→ℝ)(V:ℝ×C→M):
    let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let D:=fun w=>mfderiv A STModel V w;let γ:=H.actualOrdinarySectionForm q
    ContMDiff I RModel ∞ u→ContMDiff A STModel ∞ V→ContMDiff A I ∞ (fun z:ℝ×C=>P.eval z.1 z.2)→
    (∀a,V (u a,a)=q a)→(∀w a b,H.g (V w) (D w a) (D w b)=γ w.2 a.2 b.2)→
    (∀t a,V (t,P.eval t a)=H.flow.eval (s t) (V (0,a)))→
    ContMDiff I STModel ∞ q ∧ ∀t y a b,γ (P.eval t y) (mfderiv I I (P.eval t) y a) (mfderiv I I (P.eval t) y b)=γ y a b:=by
  intro I A D γ us vs ps mark metric move
  have qeq:q=V∘(fun y:C=>(u y,y)):=funext (fun y=>(mark y).symm)
  have qs:ContMDiff I STModel ∞ q:=qeq ▸ vs.comp (us.prodMk contMDiff_id)
  refine ⟨qs,?_⟩
  intro t y a b
  let Pₜ:=P.eval t
  let L:=H.flow.eval (s t)
  let atT:=fun x:C=>(t,Pₜ x)
  let atZero:=fun x:C=>((0:ℝ),x)
  have psm:ContMDiff I I ∞ Pₜ:=ps.comp (contMDiff_const.prodMk contMDiff_id)
  have ts:ContMDiff I A ∞ atT:=contMDiff_const.prodMk psm
  have zs:ContMDiff I A ∞ atZero:=contMDiff_const.prodMk contMDiff_id
  have fs:ContMDiff STModel STModel ∞ L:=(H.metric_stationary (s t)).1
  have B:=(mfderiv_prodMk (I:=I) (I':=RModel) (I'':=I) (f:=fun _:C=>t) (g:=Pₜ) (x:=y)
    mdifferentiableAt_const (psm.mdifferentiable (by decide) y))
  have C₀:=mfderiv_prodMk (I:=I) (I':=RModel) (I'':=I) (f:=fun _:C=>(0:ℝ)) (g:=id) (x:=y)
    mdifferentiableAt_const mdifferentiableAt_id
  have time(v:ℝ×ℝ):mfderiv I A atT y v=(0,mfderiv I I Pₜ y v):=by
    rw [show atT=(fun x:C=>(t,Pₜ x)) from rfl,B,mfderiv_const];rfl
  have zero(v:ℝ×ℝ):mfderiv I A atZero y v=(0,v):=by
    change mfderiv I A (fun x:C=>((0:ℝ),id x)) y v=_
    rw [C₀,mfderiv_const,mfderiv_id];rfl
  have same:V∘atT=L∘(V∘atZero):=funext (move t)
  let F:=mfderiv STModel STModel L (V (0,y))
  have tangent(v:ℝ×ℝ):D (atT y) (0,mfderiv I I Pₜ y v)=F (D (0,y) (0,v)):=by
    have left:mfderiv I STModel (V∘atT) y v=D (atT y) (mfderiv I A atT y v):=mfderiv_comp_apply y (vs.mdifferentiable (by decide) (atT y)) (ts.mdifferentiable (by decide) y) v
    have inn:mfderiv I STModel (V∘atZero) y v=D (atZero y) (mfderiv I A atZero y v):=mfderiv_comp_apply y (vs.mdifferentiable (by decide) (atZero y)) (zs.mdifferentiable (by decide) y) v
    have out:mfderiv I STModel (L∘(V∘atZero)) y v=F (mfderiv I STModel (V∘atZero) y v):=mfderiv_comp_apply y (fs.mdifferentiable (by decide) (V (atZero y))) ((vs.comp zs).mdifferentiable (by decide) y) v
    rw [time] at left
    rw [zero] at inn
    exact left.symm.trans ((congrArg (fun f:C→M=>mfderiv I STModel f y v) same).trans (out.trans (congrArg F inn)))
  have left:=metric (atT y) (0,mfderiv I I Pₜ y a) (0,mfderiv I I Pₜ y b)
  have right:=metric (atZero y) (0,a) (0,b)
  have isom:=((H.metric_stationary (s t)).2 (V (0,y)) (D (0,y) (0,a)) (D (0,y) (0,b))).symm
  rw [tangent a,tangent b,show V (atT y)=L (V (0,y)) from move t y] at left
  exact left.symm.trans (isom.trans right)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.angular_isometry_on_the_true_material_reference_is_forced_by_the_actual_stationary_motion_and_its_exact_spacetime_pullback
