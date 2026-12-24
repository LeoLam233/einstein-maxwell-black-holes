import TOD4_CORNER_ACTUAL_LABEL_AREA_SAME_FLOW_PRESERVING
import NULL_AREA_BASE_COORDINATE_SPLIT_R4
import NULL_AREA_CHART_SET_INTEGRAL_R2
import Mathlib.MeasureTheory.Integral.Prod
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4 MeasureTheory
abbrev originalEndRadiusAngleRead : SpaceModel≃ᵐ(ℝ×LabelPlane):=
  (nullAreaBaseSplit 0).trans MeasurableEquiv.prodComm

theorem actualOriginalLabelArea_signed_set_integral_in_its_actual_chart
    {C:Type*}[TopologicalSpace C][MeasurableSpace C][BorelSpace C]
    (A:ActualOriginalAngleMetricAtlas C)(ν:Measure C)
    (read:∀p,ν.restrict (A.chart p).source=(A.localMeasure p).restrict (A.chart p).source)
    (p:C)(D:Set C)(dm:MeasurableSet D)(ds:D⊆(A.chart p).source)
    (f:C→ℝ)(fm:Measurable f):
    (∫u in D,f u ∂ν)=∫w in (A.chart p) '' D,A.realDensity p w*f ((A.chart p).symm w):=by
  let e:=A.chart p
  have R:ν.restrict D=(A.localMeasure p).restrict D:=by
    have R:=congrArg (fun μ:Measure C=>μ.restrict D) (read p)
    rwa [Measure.restrict_restrict dm,Measure.restrict_restrict dm,inter_eq_self_of_subset_left ds] at R
  have em:=nullArea_regular_image_borel e dm ds
  have sub:e '' D⊆e.target:=by rintro _ ⟨u,hu,rfl⟩;exact e.map_source (ds hu)
  change (∫x,f x ∂ν.restrict D)=_
  rw [R]
  exact nullArea_written_chart_setIntegral e p (volume:Measure LabelPlane) (A.realDensity p) dm ds f fm
    (((A.densityContinuous p).mono sub).aemeasurable em) (fun _ _=>Real.sqrt_nonneg _)

/-- Signed local tests on the actual product of radial Lebesgue measure and
the original area. A measurable piece need not be a rectangle: its fibre may
depend on the radius, as happens after intersecting a second receiving room. -/
theorem originalEnd_the_physical_product_of_radial_measure_and_the_true_label_area_has_the_exact_signed_native_three_coordinate_integral_on_every_measurable_working_piece
    {C:Type*}[TopologicalSpace C][MeasurableSpace C][BorelSpace C]
    (A:ActualOriginalAngleMetricAtlas C)(ν:Measure C)[SFinite ν]
    (read:∀p,ν.restrict (A.chart p).source=(A.localMeasure p).restrict (A.chart p).source)
    (p:C)(Γ:Set (ℝ×C))(γm:MeasurableSet Γ)(U:Set SpaceModel)(um:MeasurableSet U)
    (source:∀s∈Γ,s.2∈(A.chart p).source)
    (target:∀z∈U,(originalEndRadiusAngleRead z).2∈(A.chart p).target)
    (same:∀r:ℝ,∀y∈(A.chart p).source,
      (r,y)∈Γ↔originalEndRadiusAngleRead.symm (r,A.chart p y)∈U)
    (w:ℝ×C→ℝ)(wm:Measurable w)(wi:IntegrableOn w Γ ((volume:Measure ℝ).prod ν))
    (f:SpaceModel→ℝ)(fi:IntegrableOn f U volume)
    (actual:∀z∈U,f z=A.realDensity p (originalEndRadiusAngleRead z).2*
      w ((originalEndRadiusAngleRead z).1,(A.chart p).symm (originalEndRadiusAngleRead z).2)):
    (∫s in Γ,w s ∂(volume:Measure ℝ).prod ν)=∫z in U,f z:=by
  classical
  let T:=originalEndRadiusAngleRead
  let e:=A.chart p
  let μ:Measure (ℝ×LabelPlane):=(volume:Measure ℝ).prod (volume:Measure LabelPlane)
  have mp:MeasurePreserving T volume μ:=(nullAreaBaseSplit_preserving 0).trans Measure.measurePreserving_swap
  let g:=U.indicator f
  let g':=g ∘ T.symm
  have gco:g'∘T=g:=funext (fun z=>congrArg g (T.symm_apply_apply z))
  have gi:Integrable (g'∘T) volume:=by rw [gco];exact (integrable_indicator_iff um).mpr fi
  have g'i:Integrable g' μ:=(mp.integrable_comp_emb T.measurableEmbedding).mp gi
  have rhs:(∫z in U,f z)=∫r:ℝ,∫v:LabelPlane,g' (r,v):=by
    rw [←integral_indicator um]
    change (∫z,g z)=_
    calc
      _=∫z,(g'∘T) z:=by rw [gco]
      _=∫a,g' a ∂μ:=mp.integral_comp T.measurableEmbedding g'
      _=_:=integral_prod _ g'i
  rw [rhs,←integral_indicator γm,integral_prod _ ((integrable_indicator_iff γm).mpr wi)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro r
  let D:Set C:=(Prod.mk r) ⁻¹' Γ
  let B:Set LabelPlane:={u|T.symm (r,u)∈U}
  have dm:MeasurableSet D:=(measurable_const.prodMk measurable_id) γm
  have bm:MeasurableSet B:=(T.symm.measurable.comp (measurable_const.prodMk measurable_id)) um
  have ds:D⊆e.source:=fun x h=>source (r,x) h
  have image:e '' D=B:=by
    ext u
    constructor
    · rintro ⟨x,d,rfl⟩;exact (same r x (ds d)).mp d
    · intro k
      have h:u∈e.target:=by
        have v:=target (T.symm (r,u)) k
        change (T (T.symm (r,u))).2∈e.target at v
        rwa [T.apply_symm_apply] at v
      refine ⟨e.symm u,?_,e.right_inv h⟩
      apply (same r _ (e.map_target h)).mpr
      rwa [e.right_inv h]
  have l:(fun x:C=>Γ.indicator w (r,x))=D.indicator (fun x=>w (r,x)):=by
    funext x;by_cases h:x∈D
    · rw [indicator_of_mem h,indicator_of_mem (show (r,x)∈Γ from h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (show (r,x)∉Γ from h)]
  have rr:(fun u:LabelPlane=>g' (r,u))=B.indicator (fun u=>A.realDensity p u*w (r,e.symm u)):=by
    funext u
    change U.indicator f (T.symm (r,u))=_
    by_cases k:u∈B
    · rw [indicator_of_mem k,indicator_of_mem (show T.symm (r,u)∈U from k),actual _ k]
      change A.realDensity p (T (T.symm (r,u))).2*w ((T (T.symm (r,u))).1,e.symm (T (T.symm (r,u))).2)=_
      rw [T.apply_symm_apply]
    · rw [indicator_of_notMem k,indicator_of_notMem (show T.symm (r,u)∉U from k)]
  change (∫ x : C, Γ.indicator w (r,x) ∂ν) = ∫ u : LabelPlane, g' (r,u)
  rw [l,rr,integral_indicator dm,integral_indicator bm,←image]
  exact actualOriginalLabelArea_signed_set_integral_in_its_actual_chart A ν read p D dm ds _ (wm.comp (measurable_const.prodMk measurable_id))
end
end EMClassification
#print axioms EMClassification.originalEnd_the_physical_product_of_radial_measure_and_the_true_label_area_has_the_exact_signed_native_three_coordinate_integral_on_every_measurable_working_piece
