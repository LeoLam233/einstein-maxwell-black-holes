import C30RSeatEndsOneBranchMass
import Mathlib.Analysis.Calculus.FDeriv.Prod
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 Tod3.RestHarmonic Tod3.SpinClifford MeasureTheory
noncomputable section
set_option autoImplicit false

/-- This is literally the radial/label measurable equivalence used by the
area formula; its radial coordinate is the old zero-th written coordinate. -/
def physicalDegreeRadiusAngleLinear : SpaceModel≃L[ℝ](ℝ×LabelPlane):=
  let e:SpaceModel≃ₗ[ℝ](ℝ×LabelPlane):={
    toEquiv:=originalEndRadiusAngleRead.toEquiv
    map_add':=by intro v w;apply Prod.ext
                 · rfl
                 · apply PiLp.ext;intro i;rfl
    map_smul':=by intro r w;apply Prod.ext
                  · rfl
                  · apply PiLp.ext;intro i;rfl }
  e.toContinuousLinearEquiv

theorem the_actual_fixed_time_three_dimensional_product_transition_keeps_radius_and_has_the_same_exact_determinant_as_its_two_angular_columns
    (a:LabelPlane→LabelPlane)(x:SpaceModel)(sm:DifferentiableAt ℝ a (originalEndRadiusAngleRead x).2):
    let L:=fun z:SpaceModel=>originalEndRadiusAngleRead.symm
      ((originalEndRadiusAngleRead z).1,a (originalEndRadiusAngleRead z).2)
    DifferentiableAt ℝ L x ∧ (fderiv ℝ L x).det=(fderiv ℝ a (originalEndRadiusAngleRead x).2).det:=by
  intro L
  let R:=physicalDegreeRadiusAngleLinear
  let z:=R x
  let B:=fderiv ℝ a z.2
  let T:ℝ×LabelPlane→L[ℝ]ℝ×LabelPlane:=
    (ContinuousLinearMap.fst ℝ ℝ LabelPlane).prod (B.comp (ContinuousLinearMap.snd ℝ ℝ LabelPlane))
  have ag:HasFDerivAt (fun u:ℝ×LabelPlane=>a u.2) (B.comp (ContinuousLinearMap.snd ℝ ℝ LabelPlane)) z:=
    sm.hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ ℝ LabelPlane).hasFDerivAt
  have pair:HasFDerivAt (fun u:ℝ×LabelPlane=>(u.1,a u.2)) T z:=
    (ContinuousLinearMap.fst ℝ ℝ LabelPlane).hasFDerivAt.prodMk ag
  have LL:HasFDerivAt L (R.symm.toContinuousLinearMap.comp (T.comp R.toContinuousLinearMap)) x:=
    R.symm.toContinuousLinearMap.hasFDerivAt.comp x (pair.comp x R.toContinuousLinearMap.hasFDerivAt)
  have split:T.toLinearMap=LinearMap.prodMap (LinearMap.id:ℝ→ₗ[ℝ]ℝ) B.toLinearMap:=by
    apply LinearMap.ext;intro u;rfl
  let Q:=R.symm.toLinearEquiv
  refine ⟨LL.differentiableAt,?_⟩
  rw [LL.fderiv]
  change LinearMap.det ((Q: (ℝ×LabelPlane)→ₗ[ℝ]SpaceModel) ∘ₗ T.toLinearMap ∘ₗ
      (Q.symm:SpaceModel→ₗ[ℝ](ℝ×LabelPlane)))=B.toLinearMap.det
  rw [LinearMap.det_conj,split,LinearMap.det_prodMap,LinearMap.det_id,one_mul]

/-- Freeze the actual angular isometry at the height of a given source
point. The target test is the one and the same physical reference inverse
T and its actual area density g.  Neither a common chart for intermediate
angular times nor an orientation on the compact label is required. -/
theorem every_fixed_material_translation_of_the_same_original_reference_inverse_has_exactly_the_true_density_read_by_the_source_screen_times_the_translated_reference_test
    {C:Type*}[TopologicalSpace C][MeasurableSpace C][BorelSpace C]
    (A:ActualOriginalAngleMetricAtlas C)(P:C≃ₜC)(iso:A.Isometry P)
    (p q:C)(T:OpenPartialHomeomorph (ℝ×C) SpaceModel)(g:ℝ×C→ℝ)(f:SpaceModel→ℝ)
    (values:∀u∈T.source,g u=|(fderiv ℝ (fun z=>T ((originalEndTrueAngularProductRoom A q).symm z))
      (originalEndTrueAngularProductRoom A q u)).det| *f (T u)/A.realDensity q (A.chart q u.2))
    (smooth:ContDiffOn ℝ ∞ (fun z=>T ((originalEndTrueAngularProductRoom A q).symm z))
      (((originalEndTrueAngularProductRoom A q).symm.trans T).source))
    (x:SpaceModel):
    let D:=originalEndRadiusAngleRead;let e:=A.chart p;let n:=A.chart q
    let w:=((D x).1,P (e.symm (D x).2))
    let F:=fun z:SpaceModel=>T ((D z).1,P (e.symm (D z).2))
    (D x).2∈e.target → w.2∈n.source→w∈T.source → 0<A.realDensity q (n w.2) →
    |(fderiv ℝ F x).det| *f (F x)=A.realDensity p (D x).2*g w:=by
  intro D e n w F xe wn wt dn
  let a:=originalEndTrueAngularProductRoom A q
  let θ:LabelPlane→LabelPlane:=n∘P∘e.symm
  let L:=fun z:SpaceModel=>D.symm ((D z).1,θ (D z).2)
  let B:=fun z:SpaceModel=>T (a.symm z)
  have isom:=iso p q (D x).2 xe wn
  have θd:DifferentiableAt ℝ θ (D x).2:=isom.1
  have detL:=(the_actual_fixed_time_three_dimensional_product_transition_keeps_radius_and_has_the_same_exact_determinant_as_its_two_angular_columns θ x θd)
  have aw:w∈a.source:=by
    simpa [a,originalEndTrueAngularProductRoom,OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.prod_source,n] using wn
  have atx:L x=a w:=rfl
  have active:L x∈(a.symm.trans T).source:=by
    rw [atx]
    change a w∈a.target ∧ a.symm (a w)∈T.source
    exact ⟨a.map_source aw,(a.left_inv aw).symm ▸ wt⟩
  have bp:DifferentiableAt ℝ B (L x):=
    ((smooth _ active).contDiffAt ((a.symm.trans T).open_source.mem_nhds active)).differentiableAt (by simp)
  have dAng:ContinuousAt (fun z:SpaceModel=>(D z).2) x:=
    physicalDegreeRadiusAngleLinear.continuous.continuousAt.snd
  have inAng:ContinuousAt (fun z:SpaceModel=>e.symm (D z).2) x:=by
    exact (e.symm.continuousAt xe).tendsto.comp dAng.tendsto
  have cont:ContinuousAt (fun z:SpaceModel=>P (e.symm (D z).2)) x:=P.continuous.continuousAt.comp inAng
  have ne:∀ᶠ z in 𝓝 x,P (e.symm (D z).2)∈n.source:=cont.tendsto.eventually (n.open_source.mem_nhds wn)
  have germ:(B ∘ L)=ᶠ[𝓝 x]F:=by
    filter_upwards [ne] with z hz
    change T ((D (D.symm ((D z).1,θ (D z).2))).1,n.symm (D (D.symm ((D z).1,θ (D z).2))).2)=_
    rw [D.apply_symm_apply]
    change T ((D z).1,n.symm (n (P (e.symm (D z).2))))=_
    rw [n.left_inv hz]
  have jets:fderiv ℝ F x=(fderiv ℝ B (a w)).comp (fderiv ℝ L x):=by
    rw [←germ.fderiv_eq,fderiv_comp x bp detL.1,atx]
  have mult:(fderiv ℝ F x).det=(fderiv ℝ B (a w)).det*(fderiv ℝ θ (D x).2).det:=by
    rw [jets,←detL.2]
    change LinearMap.det ((fderiv ℝ B (a w)).toLinearMap.comp (fderiv ℝ L x).toLinearMap)=_
    exact LinearMap.det_comp _ _
  have density:A.realDensity p (D x).2=|(fderiv ℝ θ (D x).2).det| *A.realDensity q (n w.2):=by
    have m:=isom.2
    change A.metric p (D x).2=(sphereTransitionMatrix (fderiv ℝ θ (D x).2)).transpose*
        A.metric q (n w.2)*sphereTransitionMatrix (fderiv ℝ θ (D x).2) at m
    unfold ActualOriginalAngleMetricAtlas.realDensity
    rw [m,chartVolume_pullback,sphereTransitionMatrix_det]
  have rd:g w=|(fderiv ℝ B (a w)).det| *f (T w)/A.realDensity q (n w.2):=values w wt
  change |(fderiv ℝ F x).det| *f (T w)=_
  rw [mult,abs_mul,density,rd]
  field_simp [dn.ne']
  <;> ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_fixed_material_translation_of_the_same_original_reference_inverse_has_exactly_the_true_density_read_by_the_source_screen_times_the_translated_reference_test
