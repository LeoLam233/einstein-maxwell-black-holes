import C30RSeatEndsASingleFiniteAtlasOfTheRealDoubleCutLabelsHasTheOriginalEquivariantOpenSaturationAndItsGenuineOverlapsOnBothOrdinaryFacesR2
import C30RSeatEndsTheAngularChartOfAnySuppliedMaterialCornerHasPreciselyItsOwnTwoPhysicalReadersAndItsFullOriginalMetric
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The actual change of labels e∘i, not merely an isometry between two
independently selected planes. At the ordinary point the parameter w writes
the true old section; the receiving chart is the one fixed by the corner. -/
def OrdinaryChangesIntoThisNativeMaterialChart {H:ClassificationInput (M:=M) (S:=S)}
    {R:OriginalC30RSignedDegreeSection H}{k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
    {l:doubleEdgeOf R}(B:RealMixedCornerPiece R k l)
    (D:OriginalCornerTransversePlane B.mark.room.axis≃L[ℝ](ℝ×ℝ))
    (c:OpenPartialHomeomorph (edgeOf R.sectionSet) (ℝ×ℝ))(x:B.chartDomain):Prop:=
  let Y:=ℝ×ℝ;let I:=𝓘(ℝ,Y);let K:=OriginalCornerTransversePlane B.mark.room.axis
  ∃(W:Set Y)(O:Set (edgeOf R.sectionSet))(i:W≃ₜO)(z:W)(w:Y→M)(T:OpenPartialHomeomorph Y K),
    IsOpen W ∧ IsOpen O ∧ z.val=0 ∧ (i z).val=x.val ∧ w 0=x.val.val.point ∧ ContMDiffAt I STModel ∞ w 0 ∧
    (∀ᶠ a:W in 𝓝 z,w a.val=(i a).val.val.point) ∧
    0∈T.source ∧ T.symm (T 0)=0 ∧ ContDiffAt ℝ ∞ T 0 ∧ ContDiffAt ℝ ∞ T.symm (T 0) ∧
    (∀v v':Y,B.mark.room.actualAngularLipMetric (T 0) (fderiv ℝ T 0 v) (fderiv ℝ T 0 v')=v.1*v'.1+v.2*v'.2) ∧
    (∀ᶠ a:W in 𝓝 z,(i a).val∈c.source ∧ c (i a).val=D (T a.val))

/-- A single genuine origin chart descends through the actual homeomorphism
from the mixed cut to material labels. On both faces its entire physical
transition is the invertible angle change of that very foot, in one fixed
linear coordinate D. Its angular metric is calculated from the true
spacetime g on the zero section; there is no differentiation of the raw
mixed cut across a sheet change. -/
theorem each_controlled_true_mixed_corner_room_and_its_two_ordinary_sides_have_one_centered_native_chart_and_the_same_original_spacetime_material_metric
    {H:ClassificationInput (M:=M) (S:=S)}{R:OriginalC30RSignedDegreeSection H}
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}{l:doubleEdgeOf R}(B:RealMixedCornerPiece R k l):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let Ed:=edgeOf R.sectionSet;let Y:=ℝ×ℝ;let I:=𝓘(ℝ,Y)
    let q:=fun a:X=>a.val.point;let o:X:=⟨l.val.val,l.property⟩
    ∃(D:OriginalCornerTransversePlane B.mark.room.axis≃L[ℝ]Y)(e:OpenPartialHomeomorph X Y)(c:OpenPartialHomeomorph Ed Y),
      o∈e.source ∧ e o=0 ∧ l.val∈c.source ∧ c l.val=0 ∧
      (∀x∈c.source,∃u:B.chartDomain,u.val=x ∧ u∈B.active ∧ (B.angle u).val∈e.source ∧
        c x=e (B.angle u).val ∧ c x=D (B.mark.room.actualDoubleAngle (B.angle u).val.val.point)) ∧
      (∀y∈e.target,let Q:=q∘e.symm
         Q y=B.mark.room.actualAngularLipImmersion (D.symm y) ∧ ContMDiffAt I STModel ∞ Q y ∧
         ∀v w:Y,H.g (Q y) (mfderiv I STModel Q y v) (mfderiv I STModel Q y w)=
           B.mark.room.actualAngularLipMetric (D.symm y) (D.symm v) (D.symm w)) ∧
      ∀u:B.chartDomain,u.val∈c.source→u.val.val.point∈H.Hplus∪H.Hminus→OrdinaryChangesIntoThisNativeMaterialChart B D c u:=by
  classical
  intro X Ed Y I q o
  obtain ⟨D,e,center,zero,er,ew⟩:=every_supplied_mark_of_the_genuine_separated_bifurcation_surface_has_a_native_screen_whose_reader_writer_and_complete_two_slot_metric_are_exactly_that_marks_original_corner_lip H o B.mark
  let j:=fun u:B.chartDomain=>(B.angle u).val
  letI :Nonempty B.chartDomain:=⟨B.origin⟩
  letI :Nonempty B.materialDomain:=⟨B.angle B.origin⟩
  let Z:=B.domainOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:B.chartDomain→Ed)
  let V:=B.materialOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:B.materialDomain→X)
  have zr(u:B.chartDomain):Z u=u.val:=congr_fun (B.domainOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply _) u
  have vr(u:B.materialDomain):V u=u.val:=congr_fun (B.materialOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply _) u
  have zs(u:B.chartDomain):u∈Z.source:=by simp [Z]
  have vs(u:B.materialDomain):u∈V.source:=by change u ∈ (Set.univ : Set ↥B.materialDomain); trivial
  have zt(u:B.chartDomain):u.val∈Z.target:=zr u ▸ Z.map_source (zs u)
  have zi(u:B.chartDomain):Z.symm u.val=u:=by rw [←zr u];exact Z.left_inv (zs u)
  let raw:=Z.symm.trans (B.angle.toOpenPartialHomeomorph.trans (V.trans e))
  have native(u:B.chartDomain):raw u.val=e (j u):=by
    change e (V (B.angle (Z.symm u.val)))=e (j u)
    rw [zi,vr]
  have enter(u:B.chartDomain):u.val∈raw.source↔j u∈e.source:=by
    constructor
    · intro hu
      have hv:=hu.2.2.2
      change V (B.angle (Z.symm u.val))∈e.source at hv
      rwa [zi,vr] at hv
    · intro hj
      refine ⟨zt u,?_⟩
      change Z.symm u.val∈(B.angle.toOpenPartialHomeomorph.trans (V.trans e)).source
      rw [zi]
      refine ⟨Set.mem_univ _,vs (B.angle u),?_⟩
      change V (B.angle u) ∈ e.source
      rw [vr]
      exact hj
  let Ac: Set Ed:=(Subtype.val:B.chartDomain→Ed) '' B.active
  have op:IsOpen Ac:=B.domainOpen.isOpenMap_subtype_val _ B.activeOpen
  let c:=raw.restrOpen Ac op
  have ac(u:B.chartDomain):u.val∈Ac↔u∈B.active:=by
    constructor
    · rintro ⟨u',hit,eq⟩
      exact (Subtype.ext eq : u'=u) ▸ hit
    · exact fun h=>⟨u,h,rfl⟩
  have rel(u:B.chartDomain):u.val∈c.source↔j u∈e.source ∧ u∈B.active:=by
    change (u.val∈raw.source ∧ u.val∈Ac)↔_
    rw [enter,ac]
  have jo:j B.origin=o:=Subtype.ext B.trueOrigin
  have cl:B.origin.val∈c.source:=(rel B.origin).2 ⟨jo.symm ▸ center,B.starts⟩
  have whole(x:Ed)(hx:x∈c.source):∃u:B.chartDomain,u.val=x ∧ u∈B.active ∧ j u∈e.source ∧
      c x=e (j u) ∧ c x=D (B.mark.room.actualDoubleAngle (q (j u))):=by
    obtain ⟨u,active,eq⟩:=(show x∈Ac from hx.2)
    have h:= (rel u).1 (eq.symm ▸ hx)
    have read:c x=e (j u):=eq ▸ native u
    exact ⟨u,eq,active,h.1,read,read.trans (er (j u) h.1).1⟩
  refine ⟨D,e,c,center,zero,B.atOrigin ▸ cl,?_,whole,?_,?_⟩
  · calc
      c l.val=c B.origin.val:=congrArg c B.atOrigin.symm
      _=e (j B.origin):=native _
      _=0:=by rw [jo];exact zero
  · intro y hy Q
    exact ⟨(ew y hy).1,(ew y hy).2.1,(ew y hy).2.2.1⟩
  · intro u uc sign
    have data(b:Bool)(F:B.mark.room.ActualPhysicalFootChart b B.mark.side)
        (h:ChangesToTheSamePhysicalCornerOrigin R l.val B.mark B.chartDomain B.materialDomain B.angle b F u):
        OrdinaryChangesIntoThisNativeMaterialChart B D c u:=by
      obtain ⟨W,O,i,z,w,T,wo,oo,zz,iz,wz,ws,point,ts,_,back,smooth,inv,_,gram,real⟩:=h
      have ct:Tendsto (fun y:W=>(i y).val) (𝓝 z) (𝓝 u.val):=iz ▸ (continuous_subtype_val.comp i.continuous).tendsto z
      refine ⟨W,O,i,z,w,T,wo,oo,zz,iz,wz,ws,point,ts,back,smooth,inv,gram,?_⟩
      filter_upwards [real,ct.eventually (c.open_source.eventually_mem uc)] with a h ca
      obtain ⟨v,same,_,_,_,pay⟩:=whole (i a).val ca
      exact ⟨ca,pay.trans (congrArg D ((h.2 v same).symm))⟩
    rcases sign with plus|minus
    · exact data true B.future (B.futureChange u ((rel u).1 uc).2 plus)
    · exact data false B.past (B.pastChange u ((rel u).1 uc).2 minus)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_controlled_true_mixed_corner_room_and_its_two_ordinary_sides_have_one_centered_native_chart_and_the_same_original_spacetime_material_metric
