import TOD6_OTHER_END_ACTUAL_C30R_THE_DISTINGUISHED_COORIENTED_SECTION_OWNS_ITS_INTRINSIC_THREE_METRIC_AND_PHYSICAL_VOLUME_IN_EVERY_NATIVE_GRAPH_INCLUDING_CRITICAL_ORBIT_PROJECTIONS_R5
import TOD6_OTHER_END_ACTUAL_C30R_THE_FUTURE_OBSERVER_AND_THE_ACTUAL_ORIENTED_SPACETIME_INDUCE_ONE_LOCALLY_CONSTANT_ORIENTATION_ON_ALL_REAL_SPATIAL_SECTION_CHARTS_EVEN_WHEN_THE_STATIONARY_FIELD_IS_TANGENT
import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_SPACETIME_FRAME_OF_AN_EMBEDDED_SPACELIKE_SECTION_AND_THE_REAL_STATIONARY_PRODUCT_GIVE_THE_EXACT_SIGNED_JACOBIAN_OF_ITS_ORBIT_PROJECTION_EVEN_AT_CRITICAL_POINTS_R2
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_GENUINE_ORIENTED_SPATIAL_METRIC_ATLAS_HAS_AN_ACTUAL_SHRUNK_ISOMETRICALLY_REFLECTED_ATLAS_WITH_POSITIVE_JACOBIANS_AND_THE_UNCHANGED_ORIGINAL_METRIC_DENSITIES_R3
import integration_tod3.RestActualOriginalPhysicalEndReceipt
import integration_tod3.RestActualNativeSectionAmbientFrame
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

open Tod4 Tod3.SpinClifford Tod3.RestHarmonic Matrix
/-- In its material graph charts the sign comes from the physical future
observer.  This gives a real positively oriented metric atlas on the very
same original section; no global stationary transversality is assumed. -/
theorem ClassificationInput.actualSection_the_native_cooriented_original_section_owns_a_true_positive_spatial_atlas_and_its_chart_signs_are_the_ones_of_the_original_spacetime_future_observer
    (H:ClassificationInput (M:=M) (S:=S))(G:Set H.outside)(o:ActualOrientationOn H.outside)
    (all:∀p:G,ActualS1CoorientedInteriorPhysicalGerm H G p.val):
    ∃(A:∀p:G,ActualOriginalSectionPhysicalChartData G p)(B B':ActualSpatialMetricAtlas G)
      (P:RestActualSpatialSectionCoordinates B (fun x:G=>x.val.val) H.outside),
      let sign:=fun p:G=>P.futurePhysicalSign o p (B.chart p p)
      (∀p,B.chart p=(A p).chart)∧
      (∀p,B.metric p=restMassActualNativeSpatialSectionPull ((fun v:G=>v.val.val)∘(B.chart p).symm) H.g)∧
      (∀p y,y∈(B.chart p).target→(P.futureFrameAt p y).det≠0)∧
      (∀p,(B'.chart p).source⊆(B.chart p).source)∧
      (∀p x,B'.chart p x=sign p • B.chart p x)∧
      (∀p y,(B'.chart p).symm y=(B.chart p).symm (sign p • y))∧
      (∀p y,B'.metric p y=B.metric p (sign p • y)) ∧
      (∀p q x,x∈(B'.chart p).source∩(B'.chart q).source→0<(actualSpatialJacobian (B'.transition p q) (B'.chart p x)).det)∧
      (∀p,P.anchor p=(A p).ambient)∧(∀p,sign p*sign p=1)∧
      letI : ChartedSpace SpaceModel G:=ActualOriginalSectionPhysicalChartData.nativeManifoldAtlas A
      letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
      IsManifold CutModel ∞ G ∧ ContMDiff CutModel STModel ∞ (fun v:G=>v.val.val) ∧
      ContMDiff CutModel CutModel ∞ (fun v:G=>H.actualOrbitProjection v.val)∧
      (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (B.chart p).symm (B.chart p).target)∧
      ∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (B'.chart p).symm (B'.chart p).target:=by
  classical
  obtain ⟨A,Θ⟩:=H.actualSection_its_own_cooriented_smooth_subspace_has_the_true_spatial_metric_and_volume_with_all_native_transition_laws G all
  letI : ChartedSpace SpaceModel G:=ActualOriginalSectionPhysicalChartData.nativeManifoldAtlas A
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ G:=Θ.1
  obtain ⟨B,bc,bm,_,bs⟩:=Θ.2.2.2
  let s:=fun v:G=>v.val.val
  let j:=fun p:G=>s∘(B.chart p).symm
  have ws(p:G):ContMDiffOn NativeSpaceModel STModel ∞ (j p) (B.chart p).target:=Θ.2.1.comp_contMDiffOn (bs p).2
  have ambient(p x:G)(hx:x∈(B.chart p).source):s x∈(extChartAt STModel (A p).ambient).source:=
    ((A p).readSmooth x ((bc p) ▸ hx)).1
  let P:RestActualSpatialSectionCoordinates B s H.outside:={
    anchor:=fun p=>(A p).ambient
    ambient:=ambient
    image:=fun x _=>x.val.property
    smooth:=fun p=>(rest_mass_actual_native_section_true_written_Cinfty (j p) (B.chart p).target (A p).ambient (ws p)).mono
      (fun y hy=>⟨hy,ambient p _ ((B.chart p).map_target hy)⟩) }
  have rank(p:G)(y:SpaceModel)(hy:y∈(B.chart p).target):(P.futureFrameAt p y).det≠0:=by
    let c:=B.chart p
    let z:=j p y
    let a:=(A p).ambient
    let e:=extChartAt STModel a
    let v:=c.symm y
    have hw:=(A p).writeSmooth y (show y∈(A p).chart.target by rwa [←bc p])
    have eq: e∘j p =ᶠ[𝓝 y] e∘(A p).writer:=by
      filter_upwards [c.open_target.eventually_mem hy] with t ht
      have hs:=((A p).writeSmooth t (show t∈(A p).chart.target by rwa [←bc p])).1
      change e (s ((B.chart p).symm t))=e ((A p).writer t)
      rw [bc p]
      exact congrArg e hs
    have inj:Injective (fderiv ℝ (P.read p) y):=by
      change Injective (fderiv ℝ (e∘j p) y)
      rw [eq.fderiv_eq]
      exact hw.2.2.2.1
    obtain ⟨O,d,oo,vo,dc,po,germ⟩:=(all v).2
    have es:z∈e.source:=ambient p v (c.map_target hy)
    have js:ContMDiffAt NativeSpaceModel STModel ∞ (j p) y:=(ws p y hy).contMDiffAt (c.open_target.mem_nhds hy)
    have con:=H.the_actual_positive_causal_coorientation_of_the_same_section_gives_its_true_spatial_writer_strict_positive_physical_gram_at_every_interior_point
      G c y hy (j p) a d (Eventually.of_forall fun _=>rfl) es js inj
      ((dc.contMDiffAt (oo.mem_nhds vo)).mdifferentiableAt (by simp)) (po v.val.val vo) germ
    let V:=writtenTime H.timeDirection a (e z)
    let R:=fderiv ℝ (P.read p) y
    let J:=mfderiv STModel STModel e z
    let I:=mfderiv STModel STModel e.symm (e z)
    let Λ : TVec z →L[ℝ] ℝ := mfderiv STModel RModel d z
    let L:SpaceTimeModel→L[ℝ]ℝ:=Λ.comp I
    have inv(w:TVec z):I (J w)=w:=physicalTangent_chart_right_inverse_at_source a z es w
    have vf:V=J (H.timeDirection z):=by
      change mfderiv STModel STModel e (e.symm (e z)) (H.timeDirection (e.symm (e z)))=J (H.timeDirection z)
      rw [e.left_inv es]
    have pv:0<L V:=by
      change (0 : ℝ) < Λ (I V)
      rw [vf,inv]
      exact con.2.2.1
    have tr:R=J.comp (mfderiv NativeSpaceModel STModel (j p) y):=
      rest_mass_actual_native_section_transfer_deriv (j p) y a js es
    have ker(u:SpaceModel):L (R u)=0:=by
      change Λ (I (R u))=0
      rw [tr]
      change Λ (I (J (mfderiv NativeSpaceModel STModel (j p) y u))) = 0
      rw [inv]
      exact con.2.1 u
    exact (originalSection_the_actual_future_coorientation_and_the_true_stationary_product_columns_give_the_exact_signed_jacobian_of_the_orbit_projection_and_its_true_far_sign
       V V R R L 0 (ContinuousLinearMap.id ℝ SpaceModel) pv inj ker (fun t=>by simp)).1
  have unit(p:G)(y:SpaceModel)(hy:y∈(B.chart p).target):P.futurePhysicalSign o p y*P.futurePhysicalSign o p y=1:=by
    let r:=o.sign (P.anchor p) (P.read p y)
    let b:=restMassActualDetOrientation (P.futureFrameAt p y).det
    have hr:r*r=1:=by
      rcases o.sign_unit (P.anchor p) (P.read p y) (P.read_mem hy).1 (P.read_mem hy).2 with h|h <;>
        change o.sign (P.anchor p) (P.read p y)*o.sign (P.anchor p) (P.read p y)=1 <;> rw [h] <;> norm_num
    have hb:b*b=1:=rest_mass_actual_det_orientation_squared (rank p y hy)
    change (r*b)*(r*b)=1
    calc
      _=(r*r)*(b*b):=by ring
      _=1:=by rw [hr,hb,mul_one]
  obtain ⟨B',small,fwd,bwd,met,_,trans⟩:=
    originalSection_each_true_spatial_metric_atlas_with_the_actual_spacetime_orientation_has_a_genuine_positive_atlas_with_the_same_physical_metric_coefficients_at_corresponding_points
      B (P.futurePhysicalSign o) unit (fun p y hy=>P.futurePhysicalSign_local o p y hy (rank p y hy)) (P.futurePhysicalSign_overlap o)
  let ε:=fun p:G=>P.futurePhysicalSign o p (B.chart p p)
  have sq(p:G):ε p*ε p=1:=unit p _ ((B.chart p).map_source (B.memSource p))
  have twice(p:G)(z:SpaceModel):ε p • (ε p • z)=z:=by rw [smul_smul,sq,one_smul]
  have reflect(p:G):ContMDiffOn NativeSpaceModel CutModel ∞ (B'.chart p).symm (B'.chart p).target:=by
    let J:SpaceModel→L[ℝ]SpaceModel:=ε p • ContinuousLinearMap.id ℝ SpaceModel
    have jC:ContMDiff NativeSpaceModel NativeSpaceModel ∞ J:=contMDiff_iff_contDiff.mpr J.contDiff
    have target(y:SpaceModel)(hy:y∈(B'.chart p).target):J y∈(B.chart p).target:=by
      have app:=congrArg (fun v:SpaceModel=>ε p • v) ((B'.chart p).right_inv hy)
      rw [fwd] at app
      change ε p • (ε p • B.chart p ((B'.chart p).symm y))=J y at app
      rw [twice] at app
      exact app ▸ (B.chart p).map_source (small p ((B'.chart p).map_target hy))
    have eq:((B'.chart p).symm:SpaceModel→G)=(B.chart p).symm∘J:=funext (bwd p)
    rw [eq]
    exact (bs p).2.comp jC.contMDiffOn target
  exact ⟨A,B,B',P,bc,bm,rank,small,fwd,bwd,met,trans,fun _=>rfl,sq,Θ.1,Θ.2.1,Θ.2.2.1,fun p=>(bs p).2,reflect⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualSection_the_native_cooriented_original_section_owns_a_true_positive_spatial_atlas_and_its_chart_signs_are_the_ones_of_the_original_spacetime_future_observer
