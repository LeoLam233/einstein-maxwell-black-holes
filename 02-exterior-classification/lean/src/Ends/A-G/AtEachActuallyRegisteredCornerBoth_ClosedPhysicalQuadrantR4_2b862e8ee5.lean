import TOD2_CORNER_GNC_ACTUAL_SHEET_RADIAL_JETS_CONSTANT_IN_TIME_R2
import C30RSeatEndsBothOriginalFieldsOnAMovingCompletedArmAgreeUpToTheClosedCornerByTheirTruePositiveWedgeWithoutAnyOriginalSpacetimePointAtAnOmittedOriginR4
import integration_tod3.RestActualNativeSpacetimeTensorPull

open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic WedgeEdge Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
local notation "X" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Z" => (ℝ×(ℝ×Ω))

/-- A physical overlap is much stronger than having a second abstract
chart: the radius/angle wedge is mapped by the SAME old signed physical
geodesic J on every sufficiently small positive half (including B=0).
At every actually attained old label the written map has a genuine
four-dimensional smooth inverse at its OLD intersection event. -/
def ActualPhysicalOverlapWrittenBy
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (J:ℝ→ℝ×C→M)(κ:ℝ)(y:C)(m:M)(j:ℝ×(ℝ×Ω)→M):Prop:=
    let c:=chartAt Ω y;let b:=c y;let e:=extChartAt STModel m;let x:(ℝ×Ω):=(0,b)
    j (0,x)=m ∧
      (∃U:Set (ℝ×(ℝ×Ω)),IsOpen U ∧ ((0:ℝ),x)∈U ∧
        (∀z∈U,j z∈e.source ∧ ContMDiffAt 𝓘(ℝ,ℝ×(ℝ×Ω)) STModel ∞ j z) ∧
        ∀z∈U,0<z.2.1→j z=J (κ*z.2.1*z.1/2) (Real.log z.2.1/κ,c.symm z.2.2)) ∧
      ∃I:OpenPartialHomeomorph (ℝ×(ℝ×Ω)) SpaceTimeModel,(0,x)∈I.source ∧ e m∈I.target ∧
        (∀u,I u=e (j u)) ∧ I.symm (e m)=(0,x) ∧ ContDiffAt ℝ ∞ I.symm (e m) ∧
        (∀ᶠ z in 𝓝 ((0:ℝ),x),I.symm (e (j z))=z) ∧ ∀ᶠ w in 𝓝 (e m),e (j (I.symm w))=w

def ActualPhysicalOverlapOfTheSameCompletedWedge
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (J:ℝ→ℝ×C→M)(κ:ℝ)(y:C)(m:M):Prop:=
    ∃ j:ℝ×(ℝ×Ω)→M,ActualPhysicalOverlapWrittenBy J κ y m j

private theorem everyTrueClosedQuadrantWord (O:Set X)(op:IsOpen O)(f h:X→ℝ)
    (sf:ContDiffOn ℝ ∞ f O)(sh:ContDiffOn ℝ ∞ h O)
    (same:∀z∈O,0<z 0→0<z 1→f z=h z)
    (I:List Ix4)(p:X)(pin:p∈O)(a:0≤p 0)(b:0≤p 1):
    gncActualOrdinaryWord I f p=gncActualOrdinaryWord I h p:=by
  let D:=O∩{z:X|0<z 0 ∧ 0<z 1}
  have od:IsOpen D:=op.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))
  have word(I:List Ix4):ContDiffOn ℝ ∞ (gncActualOrdinaryWord I f) O ∧ ContDiffOn ℝ ∞ (gncActualOrdinaryWord I h) O ∧
      EqOn (gncActualOrdinaryWord I f) (gncActualOrdinaryWord I h) D:=by
    induction I with
    | nil => exact ⟨sf,sh,fun z hz=>same z hz.1 hz.2.1 hz.2.2⟩
    | cons i l ih =>
      refine ⟨gnc_actual_smooth_partial_on_open _ O op ih.1 i,gnc_actual_smooth_partial_on_open _ O op ih.2.1 i,?_⟩
      intro z hz
      have eq:gncActualOrdinaryWord l f=ᶠ[𝓝 z]gncActualOrdinaryWord l h:=
        (od.eventually_mem hz).mono (fun y hy=>ih.2.2 hy)
      change chartPartial (gncActualOrdinaryWord l f) z i=chartPartial (gncActualOrdinaryWord l h) z i
      unfold chartPartial;rw [eq.fderiv_eq]
  have atp:p∈closure D:=the_two_positive_normal_coordinates_are_dense_in_the_genuine_closed_quadrant_of_each_open_room O op p pin a b
  letI : (𝓝[D] p).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp atp
  obtain ⟨fs,hs,eq⟩:=word I
  have l:ContinuousAt (gncActualOrdinaryWord I f) p:=((fs p pin).contDiffAt (op.mem_nhds pin)).continuousAt
  have r:ContinuousAt (gncActualOrdinaryWord I h) p:=((hs p pin).contDiffAt (op.mem_nhds pin)).continuousAt
  apply tendsto_nhds_unique_of_eventuallyEq (l.continuousWithinAt (s:=D)) (r.continuousWithinAt (s:=D))
  have mem : D ∈ 𝓝[D] p := self_mem_nhdsWithin
  filter_upwards [mem] with z hz
  exact eq hz

private theorem physicalTensorsAgreeAtEqualGerms (j k:X→M)(β:MetricField M)(p:X)(eq:j=ᶠ[𝓝 p]k):
    restMassActualNativeSpacetimeTensorPull j β p=restMassActualNativeSpacetimeTensorPull k β p:=by
  have hd:=eq.mfderiv_eq (I:=NativeSpaceTimeModel) (I':=STModel)
  ext i q
  change β (j p) (mfderiv NativeSpaceTimeModel STModel j p (eAxis i)) (mfderiv NativeSpaceTimeModel STModel j p (eAxis q))=
    β (k p) (mfderiv NativeSpaceTimeModel STModel k p (eAxis i)) (mfderiv NativeSpaceTimeModel STModel k p (eAxis q))
  rw [hd,eq.self_of_nhds]
  rfl

/-- The old spacetime and true fields occur only at attained labels. The
closed quadrant of a nonmaterial chart may extend past M. At an attained
label, however, a whole signed smooth original spacetime chart exists
and ALL jets of both written fields on the closed wedge are its jets,
including all normal derivatives at the vertex and each half axis.
The physical inverse is retained with that exact same j, not reselected. -/
theorem each_actual_signed_origin_chart_of_the_true_mixed_R20_arm_recovers_every_closed_quadrant_jet_of_both_fields_from_the_original_smooth_metric_and_Faraday_tensor
    (H:ClassificationInput (M:=M) (S:=S)){C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (J:ℝ→ℝ×C→M)(κ:ℝ)(y:C)(m:M)(j:Z→M)(phys:ActualPhysicalOverlapWrittenBy J κ y m j)
    (U:Set X)(op:IsOpen U)(G F:Cov2)
    (centre:(chartAt Ω y y).1 • eAxis 2+(chartAt Ω y y).2 • eAxis 3∈U)
    (sm:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U ∧ ContDiffOn ℝ ∞ (fun z=>F z i j) U)
    (written:let c:=chartAt Ω y;let map:=fun z:X=>J (κ*z 0*z 1/2) (Real.log (z 0)/κ,c.symm (z 2,z 3))
             ∀z∈U,0<z 0→0<z 1→G z=restMassActualNativeSpacetimeTensorPull map H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull map H.F z):
    let c:=chartAt Ω y;let b:=c y;let z₀:=b.1 • eAxis 2+b.2 • eAxis 3;let η:=fun z:X=>(z 1,z 0,z 2,z 3)
    let e:=extChartAt STModel m
    j (η z₀)=m ∧
      (∃I:OpenPartialHomeomorph Z X,η z₀∈I.source ∧ e m∈I.target ∧ (∀u,I u=e (j u)) ∧
        I.symm (e m)=η z₀ ∧ ContDiffAt ℝ ∞ I.symm (e m)) ∧
      ∃O:Set X,IsOpen O ∧ z₀∈O ∧ O⊆U ∧ ContMDiffOn NativeSpaceTimeModel STModel ∞ (j∘η) O ∧
        (∀z∈O,0<z 0→(j∘η) z=J (κ*z 0*z 1/2) (Real.log (z 0)/κ,c.symm (z 2,z 3))) ∧
        ∀z∈O,0≤z 0→0≤z 1→∀(I:List Ix4)(i l:Ix4),
          (gncActualOrdinaryWord I (fun x=>G x i l) z=
            gncActualOrdinaryWord I (fun x=>restMassActualNativeSpacetimeTensorPull (j∘η) H.g x i l) z) ∧
          (gncActualOrdinaryWord I (fun x=>F x i l) z=
            gncActualOrdinaryWord I (fun x=>restMassActualNativeSpacetimeTensorPull (j∘η) H.F x i l) z):=by
  classical
  intro c b z₀ η e
  obtain ⟨j0,⟨S₀,os,center,reg,agree⟩,I,isrc,idst,iw,inv,dinv,_,_⟩:=phys
  have hs:ContDiff ℝ ∞ η:=by dsimp [η];fun_prop
  have e₀:η z₀=((0:ℝ),0,b):=by ext <;> simp [η,z₀,eAxis]
  let O:=U∩η ⁻¹' S₀
  have oo:IsOpen O:=op.inter (os.preimage hs.continuous)
  have zo:z₀∈O:=⟨centre,show η z₀ ∈ S₀ by rw [e₀]; exact center⟩
  let k:=fun z:X=>J (κ*z 0*z 1/2) (Real.log (z 0)/κ,c.symm (z 2,z 3))
  have sj:ContMDiffOn NativeSpaceTimeModel STModel ∞ (j∘η) O:=by
    intro z hz
    have sη:ContMDiffAt NativeSpaceTimeModel 𝓘(ℝ,Z) ∞ η z:=contMDiffAt_iff_contDiffAt.mpr (hs.contDiffAt)
    exact ((reg (η z) hz.2).2.comp z sη).contMDiffWithinAt
  have pos(z:X)(hz:z∈O)(za:0<z 0):(j∘η) z=k z:=agree (η z) hz.2 za
  have cmp(z:X)(hz:z∈O)(za:0<z 0)(zb:0<z 1):
      G z=restMassActualNativeSpacetimeTensorPull (j∘η) H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull (j∘η) H.F z:=by
    have eq:(j∘η)=ᶠ[𝓝 z]k:=by
      filter_upwards [oo.mem_nhds hz,(isOpen_lt continuous_const (axisRead 0).continuous).mem_nhds za] with x hx hp
      exact pos x hx hp
    obtain ⟨a,b⟩:=written z hz.1 za zb
    exact ⟨a.trans (physicalTensorsAgreeAtEqualGerms _ k H.g z eq).symm,b.trans (physicalTensorsAgreeAtEqualGerms _ k H.F z eq).symm⟩
  have sg:=rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor (j∘η) H.g H.g_smooth O oo sj
  have sF:=rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor (j∘η) H.F H.F_smooth O oo sj
  refine ⟨(congrArg j e₀).trans j0,⟨I,show η z₀ ∈ I.source by rw [e₀]; exact isrc,idst,iw,inv.trans e₀.symm,dinv⟩,O,oo,zo,inter_subset_left,sj,pos,?_⟩
  intro z hz za zb I i l
  refine ⟨everyTrueClosedQuadrantWord O oo _ _ ((sm i l).1.mono inter_subset_left) (sg i l)
    (fun x hx hA hB=>congrArg (fun q:Matrix Ix4 Ix4 ℝ=>q i l) (cmp x hx hA hB).1) I z hz za zb,?_⟩
  exact everyTrueClosedQuadrantWord O oo _ _ ((sm i l).2.mono inter_subset_left) (sF i l)
    (fun x hx hA hB=>congrArg (fun q:Matrix Ix4 Ix4 ℝ=>q i l) (cmp x hx hA hB).2) I z hz za zb
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_actual_signed_origin_chart_of_the_true_mixed_R20_arm_recovers_every_closed_quadrant_jet_of_both_fields_from_the_original_smooth_metric_and_Faraday_tensor
