import C30RSeatEndsProductAngleArea
import NULL_AREA_BASE_SPLIT_LINEAR
import TOD4_CORNER_ACTUAL_S1_SIGNED_PROPER_STOKES_R4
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

open Tod4 Tod3.SpinClifford Matrix MeasureTheory

/-- This is precisely the radius/angle coordinate permutation used by the
product area formula; it also has both topological directions. -/
def originalEndActualRadiusAngleHomeo : SpaceModel ≃ₜ (ℝ×LabelPlane) where
  toEquiv := originalEndRadiusAngleRead.toEquiv
  continuous_toFun := by
    let r:SpaceModel→L[ℝ]ℝ:=LinearMap.toContinuousLinearMap
      {toFun:=fun v=>v 0,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
    let a:SpaceModel→L[ℝ]LabelPlane:=LinearMap.toContinuousLinearMap
      {toFun:=fun v=>WithLp.toLp 2 (fun i:Fin 2=>v ((0:Fin 3).succAbove i)),
       map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
    exact r.continuous.prodMk a.continuous
  continuous_invFun := (nullAreaBaseSplit_symm_contDiff 0 (n:=∞)).continuous.comp
    (continuous_snd.prodMk continuous_fst)

def originalEndTrueAngularProductRoom {C:Type*}[TopologicalSpace C]
    (A:ActualOriginalAngleMetricAtlas C)(p:C) : OpenPartialHomeomorph (ℝ×C) SpaceModel:=
  ((OpenPartialHomeomorph.refl ℝ).prod (A.chart p)).trans
    originalEndActualRadiusAngleHomeo.symm.toOpenPartialHomeomorph

private theorem extend_in_one_true_branch
    {X Z:Type*}[TopologicalSpace X][T2Space X][TopologicalSpace Z]
    (T:OpenPartialHomeomorph X Z)(K:Set Z)(kc:IsCompact K)(kt:K⊆T.target)
    (b:X→ℝ)(bc:ContinuousOn b T.source)(off:∀x∈T.source,T x∉K→b x=0):
    let g:=T.source.indicator b
    Continuous g∧HasCompactSupport g∧
    IsCompact (T.symm '' K)∧T.symm '' K⊆T.source∧
    (∀x∉T.symm '' K,g x=0):=by
  classical
  intro g
  let L:=T.symm '' K
  have lc:IsCompact L:=kc.image_of_continuousOn (T.symm.continuousOn.mono kt)
  have ls:L⊆T.source:=by rintro _ ⟨z,h,rfl⟩;exact T.map_target (kt h)
  have zero(x:X)(hx:x∉L):g x=0:=by
    by_cases xs:x∈T.source
    · rw [show g x=b x from indicator_of_mem xs b]
      apply off x xs
      intro h
      exact hx ⟨T x,h,T.left_inv xs⟩
    · exact indicator_of_notMem xs b
  have gc:Continuous g:=by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases xs:x∈T.source
    · exact (bc.continuousAt (T.open_source.mem_nhds xs)).congr
        ((T.open_source.eventually_mem xs).mono fun y hy=>(indicator_of_mem hy b).symm)
    · have xl:x∉L:=fun h=>xs (ls h)
      exact (show ContinuousAt (fun _:X=>(0:ℝ)) x from continuousAt_const).congr
        ((lc.isClosed.isOpen_compl.eventually_mem xl).mono fun y hy=>(zero y hy).symm)
  refine ⟨gc,?_,lc,ls,zero⟩
  exact lc.of_isClosed_subset isClosed_closure
    (closure_minimal (fun y hy=>by by_contra n;exact hy (zero y n)) lc.isClosed)

/-- The genuine branch, not the entire preimage, prices a compact top test by
the actual radial Lebesgue measure and the actual angular metric area. A
negative angular coordinate chart is harmless: the oriented geometric branch
is positive and its coordinate conversion uses the absolute ordinary
Jacobian here. No choice of a separate three-dimensional reference metric. -/
theorem originalEnd_the_same_target_top_test_on_each_true_reference_sheet_has_exactly_its_own_mass_in_radial_measure_times_the_original_angular_area
    {C:Type*}[TopologicalSpace C][T2Space C][SecondCountableTopology C]
    [MeasurableSpace C][BorelSpace C](A:ActualOriginalAngleMetricAtlas C)
    (ν:Measure C)[IsFiniteMeasure ν]
    (area:∀q,ν.restrict (A.chart q).source=(A.localMeasure q).restrict (A.chart q).source)
    (p:C)(pos:∀y∈(A.chart p).target,0<A.realDensity p y)
    (T:OpenPartialHomeomorph (ℝ×C) SpaceModel)
    (inside:∀x∈T.source,x.2∈(A.chart p).source)
    (sm:ContDiffOn ℝ ∞ (fun z=>T ((originalEndTrueAngularProductRoom A p).symm z))
      (((originalEndTrueAngularProductRoom A p).symm.trans T).source))
    (f:SpaceModel→ℝ)(fc:Continuous f)(K:Set SpaceModel)(kc:IsCompact K)
    (kt:K⊆T.target)(off:∀v∉K,f v=0):
    let a:=originalEndTrueAngularProductRoom A p
    let P:=fun z=>T (a.symm z)
    ∃g:ℝ×C→ℝ,Continuous g∧HasCompactSupport g∧
      Integrable g ((volume:Measure ℝ).prod ν)∧
      (∀x∈T.source,g x=|(fderiv ℝ P (a x)).det| * f (T x)/A.realDensity p (A.chart p x.2))∧
      (∀x∉T.source,g x=0)∧(∀x∉T.symm '' K,g x=0)∧
      (∫x,g x ∂(volume:Measure ℝ).prod ν)=∫v,f v:=by
  classical
  intro a P
  let D:=originalEndRadiusAngleRead
  let e:=A.chart p
  let N:=a.symm.trans T
  have asrc(x:ℝ×C):x∈a.source↔x.2∈e.source:=by
    simp [a,originalEndTrueAngularProductRoom,OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.prod_source,e]
  have av(x:ℝ×C):a x=D.symm (x.1,e x.2):=rfl
  have ws:T.source⊆a.source:=fun x hx=>(asrc x).mpr (inside x hx)
  have nt:N.target=T.target:=by
    ext v;constructor
    · exact fun h=>h.1
    · exact fun h=>⟨h,ws (T.map_target h)⟩
  have aw(x:ℝ×C)(hx:x∈a.source):a x∈N.source↔x∈T.source:=by
    change a x∈a.target∧a.symm (a x)∈T.source↔_
    rw [a.left_inv hx]
    exact and_iff_right (a.map_source hx)
  have back(z:SpaceModel)(h:z∈N.source):
      D z=((a.symm z).1,e (a.symm z).2):=by
    have t:z∈a.target:=h.1
    calc
      D z=D (a (a.symm z)):=congrArg D (a.right_inv t).symm
      _=_:=by rw [av,D.apply_symm_apply]
  have jt:ContinuousOn (fun z=>|(fderiv ℝ P z).det|) N.source:=by
    have col(i j:Ix3):ContDiffOn ℝ ∞ (fun z=>actualSpatialJacobian P z i j) N.source:=by
      let r:SpaceModel→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) i
      simp_rw [actualSpatialJacobian,actual_spatial_transfer_axis]
      change ContDiffOn ℝ ∞ (fun z=>r (fderiv ℝ P z (endUnitAxis j))) _
      exact r.contDiff.comp_contDiffOn ((sm.fderiv_of_isOpen N.open_source (m:=∞) (by simp)).clm_apply
        (contDiffOn_const (c:=endUnitAxis j)))
    have j:ContinuousOn (fun z=>(actualSpatialJacobian P z).det) N.source:=
      (actualMatrix_det_contDiffOn _ _ col).continuousOn
    have eq:(fun z=>(fderiv ℝ P z).det)=(fun z=>(actualSpatialJacobian P z).det):=
      funext (fun z=>(actual_spatial_transfer_det _).symm)
    rw [show (fun z=>|(fderiv ℝ P z).det|)=(fun z=>|(actualSpatialJacobian P z).det|) from
      congrArg (fun k:SpaceModel→ℝ=>fun z=>|k z|) eq]
    exact j.abs
  let F:=fun z=>|(fderiv ℝ P z).det| * f (P z)
  have Fc:ContinuousOn F N.source:=jt.mul (fc.comp_continuousOn sm.continuousOn)
  have ktn:K⊆N.target:=nt.symm ▸ kt
  have extF:=extend_in_one_true_branch N K kc ktn F Fc
    (fun z _ hz=>by change _*f (N z)=0;rw [off _ hz,mul_zero])
  have Fi:IntegrableOn F N.source volume:=by
    apply (integrable_indicator_iff N.open_source.measurableSet).mp
    exact extF.1.integrable_of_hasCompactSupport extF.2.1
  let u:=fun x:ℝ×C=>F (a x)/A.realDensity p (e x.2)
  let g:=T.source.indicator u
  have uc:ContinuousOn u T.source:=by
    have c:ContinuousOn (fun x:ℝ×C=>e x.2) T.source:=
      e.continuousOn.comp continuous_snd.continuousOn inside
    exact (Fc.comp (a.continuousOn.mono ws) (fun x hx=>(aw x (ws hx)).mpr hx)).div
      ((A.densityContinuous p).comp c (fun x hx=>e.map_source (inside x hx)))
      (fun x hx=>(pos _ (e.map_source (inside x hx))).ne')
  have ev(x:ℝ×C)(hx:x∈T.source):P (a x)=T x:=congrArg T (a.left_inv (ws hx))
  have gu:=extend_in_one_true_branch T K kc kt u uc (by
    intro x hx h
    change (|(fderiv ℝ P (a x)).det| * f (P (a x)))/_=0
    rw [ev x hx,off _ h,mul_zero,zero_div])
  have gi:Integrable g ((volume:Measure ℝ).prod ν):=gu.1.integrable_of_hasCompactSupport gu.2.1
  refine ⟨g,gu.1,gu.2.1,gi,?_,(fun x hx=>indicator_of_notMem hx u),gu.2.2.2.2,?_⟩
  · intro x hx
    rw [show g x=u x from indicator_of_mem hx u]
    change (|(fderiv ℝ P (a x)).det| * f (P (a x)))/_=_
    rw [ev x hx]
  have tr:∀z∈N.source,(D z).2∈e.target:=by
    intro z h;rw [back z h];exact e.map_source (inside _ h.2)
  have corr:∀r:ℝ,∀y∈e.source,(r,y)∈T.source↔D.symm (r,e y)∈N.source:=by
    intro r y hy
    rw [←av (r,y)]
    exact (aw _ ((asrc _).mpr hy)).symm
  have price:=originalEnd_the_physical_product_of_radial_measure_and_the_true_label_area_has_the_exact_signed_native_three_coordinate_integral_on_every_measurable_working_piece
    A ν area p T.source T.open_source.measurableSet N.source N.open_source.measurableSet inside tr corr
    g gu.1.measurable gi.integrableOn F Fi (by
      intro z hz
      change F z=A.realDensity p (D z).2*g ((D z).1,e.symm (D z).2)
      rw [back z hz]
      change F z=A.realDensity p (e (a.symm z).2)*g ((a.symm z).1,e.symm (e (a.symm z).2))
      rw [e.left_inv (inside (a.symm z) (show a.symm z∈T.source from hz.2))]
      change F z=A.realDensity p (e (a.symm z).2)*g (a.symm z)
      rw [show g (a.symm z)=u (a.symm z) from indicator_of_mem (show a.symm z∈T.source from hz.2) u]
      change F z=_*(F (a (a.symm z))/A.realDensity p (e (a.symm z).2))
      rw [a.right_inv hz.1]
      field_simp [(pos _ (e.map_source (inside (a.symm z) (show a.symm z∈T.source from hz.2)))).ne'])
  have diff:∀z∈N.source,HasFDerivWithinAt P (fderiv ℝ P z) N.source z:=fun z hz=>
    (((sm z hz).contDiffAt (N.open_source.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have changeVar:=(rayFlux_chart_area_change volume N.open_source.measurableSet diff N.injOn f).2
  change (∫v in N '' N.source,f v)=(∫z in N.source,F z) at changeVar
  rw [N.image_source_eq_target,nt] at changeVar
  have gr:T.source.indicator g=g:=by
    funext x;by_cases h:x∈T.source
    · exact indicator_of_mem h g
    · rw [indicator_of_notMem h,show g x=0 from indicator_of_notMem h u]
  have fr:T.target.indicator f=f:=by
    funext v;by_cases h:v∈T.target
    · exact indicator_of_mem h f
    · rw [indicator_of_notMem h,off _ (fun k=>h (kt k))]
  calc
    _=(∫x in T.source,g x ∂(volume:Measure ℝ).prod ν):=by rw [←integral_indicator T.open_source.measurableSet,gr]
    _=∫z in N.source,F z:=price
    _=∫v in T.target,f v:=changeVar.symm
    _=_:=by rw [←integral_indicator T.open_target.measurableSet,fr]
end
end EMClassification
#print axioms EMClassification.originalEnd_the_same_target_top_test_on_each_true_reference_sheet_has_exactly_its_own_mass_in_radial_measure_times_the_original_angular_area
