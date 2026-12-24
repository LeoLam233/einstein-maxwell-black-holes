import C30RSeatEndsPhysicalSmoothClockWithOrigin
import C30RSeatEndsEquivariantMaterialGeometry
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
/-- Actual C30R lines 1993–2037 for a pure sign of the marked R20 section:
no independently chosen sheet, initial velocity, possible corner, time axis
or angular measure is substituted for the originally labeled spacetime map. -/
theorem every_true_single_sheet_component_of_the_actual_signed_degree_section_generates_its_own_global_immersed_material_null_sheet_and_smooth_time_coordinates_in_original_spacetime
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)):
    let C:=c.val;let Q:=if up then H else H.horizonTimeReverse
    let q:=fun x:C=>x.val.val.point;let e:=orientedStationaryTime up
    ∃(v:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(W:(p:M)→TVec p),
      H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) v ∧
      (∀x:edgeOf R.sectionSet,FutureTimelike Q.g Q.timeDirection x.val.point (W x.val.point)) ∧
      let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (v x.val).2.2 (W (q x)))
      ∃(chart:ChartedSpace (ℝ×ℝ) C)(P:ℝ→C→C)(B:ℝ→C→ℝ×ℝ)(h:ℝ→ℝ),
      letI:ChartedSpace (ℝ×ℝ) C:=chart
      let I:=𝓘(ℝ,ℝ×ℝ);let γ:=H.actualOrdinarySectionForm q
      let d:=fun s y=>B s (P (-s) y);let Ω:=SweptAffineSet d;let G:=sweptAffineMovement P d
      let U:=regularPhysicalSheetTime P d h
      IsManifold I ∞ C ∧ (∀x,P 0 x=x) ∧ (∀s t x,P (s+t) x=P s (P t x)) ∧
      ContMDiff (RModel.prod I) I ∞ (fun w:ℝ×C=>P w.1 w.2) ∧
      (∀x (u:TangentSpace I x),u≠0→0<γ x u u) ∧
      (∀s x (u w:TangentSpace I x),γ (P s x) (mfderiv I I (P s) x u) (mfderiv I I (P s) x w)=γ x u w) ∧
      ContMDiff I STModel ∞ q ∧
      (∀i,let a:=chartAt (ℝ×ℝ) i; a i=0 ∧
            ContDiffAt ℝ ∞ (fun y:ℝ×ℝ=>phaseIn (q i) (L (a.symm y))) 0 ∧
            ∀ᶠ y:ℝ×ℝ in 𝓝 0,(L (a.symm y)).1∈(extChartAt STModel (q i)).source) ∧
      (∀s x,ActualAffineRead H (L (P s x)) (H.stationaryPhase (e s) (L x)) (B s x) ∧
          ∀a,ActualAffineRead H (L (P s x)) (H.stationaryPhase (e s) (L x)) a→a=B s x) ∧
      ContMDiff (RModel.prod I) (RModel.prod RModel) ∞ (fun w:ℝ×C=>B w.1 w.2) ∧
      (∀y,B 0 y=(0,1)) ∧ (∀s t y,B (s+t) y=affinePairComposition (B s (P t y)) (B t y)) ∧
      IsOpen Ω ∧ (∀w∈Ω,ContMDiffAt (RModel.prod I) RModel ∞ U w) ∧
      (∀s w,w∈Ω→U (G s w)=U w+s) ∧
      (∀y r,(r,y)∈Ω→∃v>0,HasDerivAt (fun b:ℝ=>U (b,y)) v r) ∧
      (∀lo hi:ℝ,IsCompact ((fun x:Ω=>U x.val) ⁻¹' Icc lo hi)) ∧
      (let J:=fun w:ℝ×C=>(H.originalCenteredAffinePhase (L w.2) w.1).1
       (∀w∈Ω,ContMDiffAt (RModel.prod I) STModel ∞ J w ∧ Injective (mfderiv (RModel.prod I) STModel J w)) ∧
       ∀s w,w∈Ω→G s w∈Ω ∧ J (G s w)=H.flow.eval (e s) (J w)) ∧
      ∃E:Ω≃ₜ(ℝ×C),(∀w:Ω,E w=(U w.val,w.val.2)) ∧ (∀t y,(E.symm (t,y)).val.2=y) ∧
       let K:=fun w:ℝ×C=>(E.symm w).val.1
       ContMDiff (RModel.prod I) RModel ∞ K ∧ ContMDiff I RModel ∞ (fun y=>K (0,y)) ∧
        (∀t y,(K (t,y),y)∈Ω ∧ U (K (t,y),y)=t) ∧ (∀w∈Ω,K (U w,w.2)=w.1):=by
  classical
  intro C Q q e
  obtain ⟨k,W,mk,wt,cx,P,B,h,man,zp,gp,ps,positive,isom,qs,seeds,pay,bs,bz,bg,op,us,sh,sl,co,hm⟩:=
    the_smooth_actual_stationary_time_and_its_entire_inverse_on_each_pure_finite_component_use_the_very_same_smooth_physical_launch_as_its_material_exponential R c up ord
  letI native:ChartedSpace (ℝ×ℝ) ↥C:=cx
  letI smooth:IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥C:=man
  let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (k x.val).2.2 (W (q x)))
  have gQ:Q.g=H.g:=by cases up <;> rfl
  have fields(y:C):H.g (L y).1 (L y).2 (L y).2=0 ∧ (L y).2≠0:=by
    have data:=(mk.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation (the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R) y.val up (ord _ y.property)).self_of_nhds
    let v:TVec (q y):=(k y.val).2.2
    have mark:Q.trueOrientedOrdinaryHorizonVelocity (q y) v:=data.2.2
    obtain ⟨a,ap,sc⟩:=(Q.normalizing_either_native_clock_direction_of_a_genuine_ordinary_ray_by_any_future_observer_gives_a_positive_multiple_of_every_intrinsic_future_mark_and_the_same_original_affine_relation (q y) data.2.1 v v (W (q y)) mark (Or.inl mark) (wt y.val)).1
    have nn:v≠0:=by
      intro hv;have h:=mark.2.1;rw [hv,map_zero,zero_apply] at h;exact lt_irrefl _ h
    have orig:Q.g (q y) v v=0:=mark.1
    change H.g (q y) (horizonObserverNormalize (Q.g (q y)) v (W (q y))) (horizonObserverNormalize (Q.g (q y)) v (W (q y)))=0 ∧ horizonObserverNormalize (Q.g (q y)) v (W (q y))≠0
    rw [sc,←gQ]
    refine ⟨?_,smul_ne_zero ap.ne' nn⟩
    rw [(Q.g (q y)).map_smul a v]
    change a • (Q.g (q y) v (a • v))=0
    rw [(Q.g (q y) v).map_smul a v,orig,smul_zero,smul_zero]
  have geom:=the_original_positive_affine_reads_and_initial_physical_null_jet_turn_the_entire_reached_stationary_sheet_into_a_true_smooth_spacetime_immersion H up P B L zp gp ps bs bz bg (fun s x=>(pay s x).1) qs positive fields seeds op
  exact ⟨k,W,mk,wt,cx,P,B,h,man,zp,gp,ps,positive,isom,qs,seeds,pay,bs,bz,bg,op,us,sh,sl,co,geom,hm⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_true_single_sheet_component_of_the_actual_signed_degree_section_generates_its_own_global_immersed_material_null_sheet_and_smooth_time_coordinates_in_original_spacetime
