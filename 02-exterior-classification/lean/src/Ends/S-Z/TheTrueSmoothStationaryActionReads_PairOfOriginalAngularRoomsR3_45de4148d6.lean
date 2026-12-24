import C30RSeatEndsTheSameNativeSectionVolumeInAnyActualMaterialAngularRoomEqualsTheFrozenReferenceAbsolutePriceTimesItsSignedAngularRecutEvenAtCriticalPointsR3
import C30RSeatEndsTheFullFrozenTranslationOfEachPhysicalAngularRoomPaysTheExactAbsoluteThreeJacobianAgainstTheSameActualScreenAreaAtItsMovingLabelR4
import C30RSeatEndsProductAngleArea
import C30RSeatEndsOneOrdinaryPhysicalAreaAndSmoothReference

open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic
noncomputable section
set_option autoImplicit false

/-- Compute the two written time derivatives with the very same (possibly
different source/receiving label charts of the) original stationary action.
The group identity, the direction in the old source coordinates and the
material derivative of the old height are consequences, not price inputs. -/
theorem a_native_moving_angular_chart_of_the_true_material_stationary_action_produces_the_two_actual_time_derivatives_and_the_germ_used_in_the_signed_angular_test
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C]
    (A:ActualOriginalAngleMetricAtlas C)(P:StationaryFlow C)(i j:C)
    (T:OpenPartialHomeomorph (ℝ×C) SpaceModel)(h:ℝ×C→ℝ)(x:SpaceModel):
    let I:=𝓘(ℝ,ℝ×ℝ);let K:=𝓘(ℝ,LabelPlane);let D:=physicalDegreeRadiusAngleLinear
    let ei:=A.chart i;let ej:=A.chart j
    let point:=fun z:SpaceModel=>((D z).1,ei.symm (D z).2)
    let hw:=h∘point
    let F:=fun w:ℝ×SpaceModel=>T ((D w.2).1,P.eval w.1 (ei.symm (D w.2).2))
    let o:=fun s:ℝ=>D.symm ((D x).1,ei (P.eval s (point x).2))
    let s:ℝ:=-hw x;let w:ℝ×C:=((point x).1,P.eval s (point x).2)
    ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×C=>P.eval z.1 z.2)→
    (∀k,ContMDiffOn I K ∞ (A.chart k) (A.chart k).source)→
    (∀k,ContMDiffOn K I ∞ (A.chart k).symm (A.chart k).target)→
    ContDiffOn ℝ ∞ (fun z=>T ((originalEndTrueAngularProductRoom A j).symm z))
      (((originalEndTrueAngularProductRoom A j).symm.trans T).source)→
    (D x).2∈ei.target→w.2∈ej.source→w∈T.source→DifferentiableAt ℝ hw x→
      DifferentiableAt ℝ F (s,x) ∧ o 0=x ∧ HasDerivAt o (deriv o 0) 0 ∧
      ((fun z:ℝ=>F (s+z,x))=ᶠ[𝓝 0] fun z:ℝ=>F (s,o z)) ∧
      HasDerivAt (fun z:ℝ=>h ((point x).1,P.eval z (point x).2)) (fderiv ℝ hw x (deriv o 0)) 0:=by
  intro I K D ei ej point hw F o s w ps sm rev ts xe wr wt hd
  let B:=ℝ×SpaceModel
  let Bm:=𝓘(ℝ,B)
  let θ:=fun z:B=>P.eval z.1 (point z.2).2
  let r:=fun z:B=>(D z.2).1
  have rs(a:B):ContDiffAt ℝ ∞ r a:=(D.contDiff.contDiffAt.comp a contDiffAt_snd).fst
  have us(a:B):ContDiffAt ℝ ∞ (fun z:B=>(D z.2).2) a:=(D.contDiff.contDiffAt.comp a contDiffAt_snd).snd
  have motion(t:ℝ):ContMDiffAt Bm I ∞ θ (t,x):=by
    have y:ContMDiffAt K I ∞ ei.symm (D x).2:=(rev i).contMDiffAt (ei.open_target.mem_nhds xe)
    have a:ContMDiffAt Bm K ∞ (fun z:B=>(D z.2).2) (t,x):=contMDiffAt_iff_contDiffAt.mpr (us _)
    have b:ContMDiffAt Bm RModel ∞ (Prod.fst:B→ℝ) (t,x):=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
    have yy := y.comp (f := fun z:B=>(D z.2).2) (t,x) a
    have pair := b.prodMk yy
    have target := ps.contMDiffAt (x:=(t,ei.symm (D x).2))
    exact target.comp (f:=fun z:B=>(z.1,ei.symm (D z.2).2)) (t,x) pair
  let rechart:=fun (k:C)(z:B)=>D.symm (r z,A.chart k (θ z))
  have chem(k:C)(t:ℝ)(kt:θ (t,x)∈(A.chart k).source):ContDiffAt ℝ ∞ (rechart k) (t,x):=by
    have cc:ContMDiffAt I K ∞ (A.chart k) (θ (t,x)):=(sm k).contMDiffAt ((A.chart k).open_source.mem_nhds kt)
    have ord:ContDiffAt ℝ ∞ (fun z:B=>A.chart k (θ z)) (t,x):=contMDiffAt_iff_contDiffAt.mp (cc.comp _ (motion t))
    exact D.symm.contDiff.contDiffAt.comp _ ((rs _).prodMk ord)
  let jref:=originalEndTrueAngularProductRoom A j
  let written:=fun z:SpaceModel=>T (jref.symm z)
  have room:w∈jref.source:=by simpa [jref,originalEndTrueAngularProductRoom,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.prod_source,ej] using wr
  have reading:rechart j (s,x)=jref w:=rfl
  have active:rechart j (s,x)∈(jref.symm.trans T).source:=by
    rw [reading]
    change jref w∈jref.target ∧ jref.symm (jref w)∈T.source
    exact ⟨jref.map_source room,(jref.left_inv room).symm ▸ wt⟩
  have real: F=ᶠ[𝓝 (s,x)] written∘(rechart j):=by
    filter_upwards [(motion s).continuousAt.tendsto.eventually (ej.open_source.mem_nhds wr)] with z hz
    change T (r z,θ z)= T ((D (D.symm (r z,ej (θ z)))).1,ej.symm (D (D.symm (r z,ej (θ z)))).2)
    rw [D.apply_symm_apply,ej.left_inv hz]
  have ff:DifferentiableAt ℝ F (s,x):=(((ts.contDiffAt ((jref.symm.trans T).open_source.mem_nhds active)).comp _ (chem j s wr)).differentiableAt (by simp)).congr_of_eventuallyEq real
  have self:(point x).2∈ei.source:=ei.map_target xe
  have θz:θ (0,x)=(point x).2:=P.zero _
  have oi:ContDiffAt ℝ ∞ o 0:=by
    have pair : ContDiffAt ℝ ∞ (fun t:ℝ=>(t,x)) 0 := contDiffAt_id.prodMk contDiffAt_const
    exact (chem i 0 (θz.symm ▸ self)).comp (f:=fun t:ℝ=>(t,x)) 0 pair
  have os:HasDerivAt o (deriv o 0) 0:=(oi.differentiableAt (by decide)).hasDerivAt
  have oz:o 0=x:=by
    change D.symm ((D x).1,ei (P.eval 0 (ei.symm (D x).2)))=x
    rw [P.zero,ei.right_inv xe];exact D.symm_apply_apply x
  have onSrc:∀ᶠ z:ℝ in 𝓝 0,P.eval z (point x).2∈ei.source:=by
    have c:ContinuousAt (fun z:ℝ=>P.eval z (point x).2) 0:=by
      have pair : ContinuousAt (fun t:ℝ=>(t,(point x).2)) 0 := continuousAt_id.prodMk continuousAt_const
      exact ps.continuous.continuousAt.comp (f:=fun t:ℝ=>(t,(point x).2)) pair
    apply c.tendsto.eventually
    rw [P.zero]
    exact ei.open_source.mem_nhds self
  have go:∀ᶠ z:ℝ in 𝓝 0,point (o z)=((point x).1,P.eval z (point x).2):=by
    filter_upwards [onSrc] with z hz
    change ((D (D.symm ((D x).1,ei (P.eval z (point x).2)))).1,ei.symm (D (D.symm ((D x).1,ei (P.eval z (point x).2)))).2)=_
    rw [D.apply_symm_apply,ei.left_inv hz]
  have exchange:((fun z:ℝ=>F (s+z,x))=ᶠ[𝓝 0] fun z:ℝ=>F (s,o z)):=by
    filter_upwards [go] with z hz
    change T ((point x).1,P.eval (s+z) (point x).2)=T ((point (o z)).1,P.eval s (point (o z)).2)
    rw [hz,P.add]
  have height:((fun z:ℝ=>h ((point x).1,P.eval z (point x).2))=ᶠ[𝓝 0] hw∘o):=by
    filter_upwards [go] with z hz
    exact congrArg h hz.symm
  have jeth:HasDerivAt (hw∘o) (fderiv ℝ hw x (deriv o 0)) 0:=by
    have c:=((oz.symm ▸ hd):DifferentiableAt ℝ hw (o 0)).hasFDerivAt.comp_hasDerivAt 0 os
    rwa [oz] at c
  exact ⟨ff,oz,os,exchange,jeth.congr_of_eventuallyEq height⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_native_moving_angular_chart_of_the_true_material_stationary_action_produces_the_two_actual_time_derivatives_and_the_germ_used_in_the_signed_angular_test
