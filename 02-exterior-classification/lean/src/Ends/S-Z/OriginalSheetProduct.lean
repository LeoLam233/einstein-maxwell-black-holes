import C30RSeatEndsOriginalSheetTime
import C30RSeatEndsFiberTimeChart
import C30RSeatEndsGraphFilling
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
set_option maxHeartbeats 0
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private def signedTimeHomeomorph(up:Bool):ℝ≃ₜℝ where
  toFun:=orientedStationaryTime up
  invFun:=orientedStationaryTime up
  left_inv:=stationary_oriented_time_squared up
  right_inv:=stationary_oriented_time_squared up
  continuous_toFun:=stationary_oriented_time_continuous up
  continuous_invFun:=stationary_oriented_time_continuous up

/-- Every actual sign-pure connected finite edge component, with no
postulated invariance or imposed premarked time, produces a true full
stationary sheet product. On that product each real physical translate
is exactly (t+s, P_s y) and the coordinate still records the original
geodesic events. This is a topological sheet chart, not a proven smooth
positive-width spacetime collar or identification of two different ends. -/
theorem all_actual_pure_connected_components_of_one_R20_cut_have_true_full_stationary_sheet_products_with_original_event_and_time_reads
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H):
    let E:=edgeOf R.sectionSet
    ∃(F:ℝ→E→E)(v:E→Bool×(M×SpaceTimeModel)),H.IntrinsicMixedFiniteSectionMark E v ∧ Continuous (fun z:ℝ×E=>F z.1 z.2) ∧
     (∀x,F 0 x=x) ∧ (∀s t x,F (s+t) x=F s (F t x)) ∧
     ∀up:Bool,let Q:=if up then H else H.horizonTimeReverse
      ∃W:(p:M)→TVec p,(∀x:E,FutureTimelike Q.g Q.timeDirection x.val.point (W x.val.point)) ∧
       ∀c:edgeComponents R.sectionSet,let C:=c.val
        (∀l∈C,l.val.point∈(if up then H.Hplus else H.Hminus))→
        let L:=fun x:C=>(x.val.val.point,horizonObserverNormalize (Q.g x.val.val.point) (v x.val).2.2 (W x.val.val.point))
        ∃(P:ℝ→C→C)(d:ℝ→C→ℝ×ℝ),(∀s x,(P s x).val=F s x.val) ∧ Continuous (fun z:ℝ×C=>d z.1 z.2) ∧
          (∀s y,let w:=H.stationaryPhase s (L (P (-s) y));ActualAffineRead H (L y) w (d s y) ∧ ∀b,ActualAffineRead H (L y) w b→b=d s y) ∧
          let Ω:=SweptAffineSet d;let G:=sweptAffineMovement P d
          IsOpen Ω ∧ ∃h:Ω≃ₜ(ℝ×C),(∀w:Ω,(h w).2=w.val.2) ∧ (∀t y,(h.symm (t,y)).val.2=y) ∧
           (∀s w,∀hw:w∈Ω,∃v:Ω,v.val=G s w ∧ h v=((h ⟨w,hw⟩).1+s,P s w.2)) ∧
           ∀w:Ω,w.val.1∈H.originalCenteredAffineDomain (L w.val.2):=by
  classical
  intro E
  obtain ⟨F,v,mv,fc,zf,gf,regions⟩:=R20_constructs_a_true_all_time_stationary_clock_on_each_original_compact_invariant_pure_sheet_from_its_own_actual_swept_affine_readings R
  refine ⟨F,v,mv,fc,zf,gf,?_⟩
  intro up Q
  obtain ⟨W,wt,paid⟩:=regions up
  refine ⟨W,wt,?_⟩
  intro c C ord L
  obtain ⟨x,hc⟩:=c.property
  have info:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
  have cx : connectedComponent x = C := hc
  have actualC:IsClopen C:=cx ▸ info.1
  have ct:IsCompact C:=cx ▸ info.2.1
  have inhabited:C.Nonempty:=⟨x,cx ▸ mem_connectedComponent⟩
  have fixed(s:ℝ)(x:C):F s x.val∈C:=by
    have h:IsClopen ((fun t:ℝ=>F t x.val) ⁻¹' C):=actualC.preimage (fc.comp (continuous_id.prodMk continuous_const))
    have base:(0:ℝ)∈((fun t:ℝ=>F t x.val) ⁻¹' C):=by change F 0 x.val∈C;rw [zf];exact x.property
    exact (show s∈((fun t:ℝ=>F t x.val) ⁻¹' C) by rw [h.eq_univ ⟨0,base⟩];exact mem_univ _)
  let P:=fun (s:ℝ)(x:C)=>(⟨F s x.val,fixed s x⟩:C)
  obtain ⟨d,dc,r,δ,dp,vc,shift,mono,full,band⟩:=paid C ct inhabited fixed ord
  refine ⟨P,d,fun _ _=>rfl,dc,r,?_⟩
  intro Ω G
  let e:=orientedStationaryTime up
  let P':=fun t:ℝ=>P (e t);let d':=fun t:ℝ=>d (e t)
  let U:=measuredSheetTimeAt P' d' δ;let V:=fun p=>e (U p)
  have eid(s:ℝ):e (e s)=s:=stationary_oriented_time_squared up s
  have hΩ:SweptAffineSet d'=Ω:=by
    ext w
    constructor
    · rintro ⟨t,h⟩;exact ⟨e t,h⟩
    · rintro ⟨s,h⟩;exact ⟨e s,by change (d (e (e s)) w.2).1=w.1;rw [eid];exact h⟩
  have fullU(y:C):Surjective (fun t:ℝ=>U ((d' t y).1,y)):=by
    intro t;obtain ⟨s,eq⟩:=full y (e t)
    exact ⟨s,(eid _).symm.trans ((congrArg e eq).trans (eid t))⟩
  have oc:IsOpen (SweptAffineSet d'):=true_joint_time_graphs_with_a_filled_strict_fibre_time_have_junctionwise_open_ranges (fun t y=>(d' t y).1) (dc.fst.comp (((stationary_oriented_time_continuous up).comp continuous_fst).prodMk continuous_snd)) U mono fullU
  have uc:ContinuousOn U (SweptAffineSet d'):=by
    have vv:ContinuousOn V (SweptAffineSet d'):=vc
    have same:U=e ∘ V:=by funext w;exact (eid _).symm
    rw [same];exact (stationary_oriented_time_continuous up).comp_continuousOn vv
  obtain ⟨h,exactH,back⟩:=open_swept_fibres_and_their_strictly_ordered_shared_time_form_an_actual_joint_homeomorphism Ω (hΩ ▸ oc) U (hΩ ▸ uc)
    (fun y=>by change StrictMonoOn _ {r:ℝ|(r,y)∈Ω};rw [←hΩ];exact mono y)
    (fun y t=>by obtain ⟨s,eq⟩:=fullU y t;exact ⟨(d' s y).1,hΩ ▸ (show ((d' s y).1,y)∈SweptAffineSet d' from ⟨s,rfl⟩),eq⟩)
  let Hm:=h.trans ((signedTimeHomeomorph up).prodCongr (Homeomorph.refl C))
  have xy(x:Ω):Hm x=(V x.val,x.val.2):=by change (e (h x).1,(h x).2)=_;rw [exactH]
  have pg(s t:ℝ)(y:C):P (s+t) y=P s (P t y):=Subtype.ext (gf s t y.val)
  have pz(y:C):P 0 y=y:=Subtype.ext (zf y.val)
  have rd(s:ℝ)(y:C):let w:=H.stationaryPhase s (L (P (-s) y));ActualAffineRead H (L y) w (d s y) ∧ ∀b,ActualAffineRead H (L y) w b→b=d s y:=r s y
  have graph:=genuine_stationary_read_cocycle H L P d pz pg rd
  refine ⟨hΩ ▸ oc,Hm,fun w=>show (Hm w).2=w.val.2 by rw [xy],?_,?_,?_⟩
  · intro t y
    have bb:=congrArg Prod.snd ((xy (Hm.symm (t,y))).symm.trans (Hm.apply_symm_apply (t,y)));exact bb
  · intro s w hw
    have keep:G s w∈Ω:=by
      obtain ⟨t,hit⟩:=hw
      exact ⟨s+t,(congrArg Prod.fst (graph s t w.2)).trans (congrArg (readLift _) hit)⟩
    refine ⟨⟨G s w,keep⟩,rfl,?_⟩
    rw [xy,xy];exact Prod.ext (shift s w (hΩ.symm ▸ hw)) rfl
  · intro w;obtain ⟨t,real⟩:=w.property;exact real ▸ (rd t w.val.2).1.1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_actual_pure_connected_components_of_one_R20_cut_have_true_full_stationary_sheet_products_with_original_event_and_time_reads
