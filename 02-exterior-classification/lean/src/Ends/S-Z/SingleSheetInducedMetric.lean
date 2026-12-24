import C30RSeatEndsGenuineSingleImmersedSheet
import C30RSeatEndsReadBackEntireSheetGram
import C30RSeatEndsTrueNullIsAngularRadical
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
theorem every_true_single_component_of_the_original_section_owns_its_whole_actual_immersed_null_sheet_with_its_metric_equal_to_the_original_positive_screen_and_its_entire_smooth_stationary_time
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
       (∀s w,w∈Ω→G s w∈Ω ∧ J (G s w)=H.flow.eval (e s) (J w)) ∧
       ∀w∈Ω,∀v u:ℝ×(ℝ×ℝ),H.g (J w) (mfderiv (RModel.prod I) STModel J w v) (mfderiv (RModel.prod I) STModel J w u)=γ w.2 v.2 u.2) ∧
      ∃E:Ω≃ₜ(ℝ×C),(∀w:Ω,E w=(U w.val,w.val.2)) ∧ (∀t y,(E.symm (t,y)).val.2=y) ∧
       let K:=fun w:ℝ×C=>(E.symm w).val.1
       ContMDiff (RModel.prod I) RModel ∞ K ∧ ContMDiff I RModel ∞ (fun y=>K (0,y)) ∧
        (∀t y,(K (t,y),y)∈Ω ∧ U (K (t,y),y)=t) ∧ (∀w∈Ω,K (U w,w.2)=w.1):=by
  classical
  intro C Q q e
  obtain ⟨k,W,mk,wt,cx,P,B,h,man,zp,gp,ps,positive,isom,qs,seeds,pay,bs,bz,bg,op,us,sh,sl,co,geom,hm⟩:=
    every_true_single_sheet_component_of_the_actual_signed_degree_section_generates_its_own_global_immersed_material_null_sheet_and_smooth_time_coordinates_in_original_spacetime R c up ord
  letI native:ChartedSpace (ℝ×ℝ) ↥C:=cx
  letI smooth:IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥C:=man
  let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (k x.val).2.2 (W (q x)))
  have gQ:Q.g=H.g:=by cases up <;> rfl
  let I:=𝓘(ℝ,ℝ×ℝ)
  have ordinary(y:C):q y∈Q.Hplus:=
    ((mk.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation (the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R) y.val up (ord _ y.property)).self_of_nhds).2.1
  have rad(y:C): H.g (q y) (L y).2 (L y).2=0 ∧ ∀u:TangentSpace I y,H.g (q y) (L y).2 (mfderiv I STModel q y u)=0:=by
    have data:=(mk.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation (the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R) y.val up (ord _ y.property)).self_of_nhds
    let v:TVec (q y):=(k y.val).2.2
    have mark:Q.trueOrientedOrdinaryHorizonVelocity (q y) v:=data.2.2
    obtain ⟨a,_,sc⟩:=(Q.normalizing_either_native_clock_direction_of_a_genuine_ordinary_ray_by_any_future_observer_gives_a_positive_multiple_of_every_intrinsic_future_mark_and_the_same_original_affine_relation (q y) data.2.1 v v (W (q y)) mark (Or.inl mark) (wt y.val)).1
    have null:Q.g (q y) v v=0:=mark.1
    have kill:=an_actual_intrinsic_ordinary_light_mark_annihilates_the_true_tangent_of_every_genuine_surface_germ_in_that_same_visible_horizon Q q y (qs.contMDiffAt.of_le (by simp)) (Eventually.of_forall ordinary) v mark (W (q y))
    constructor
    · change H.g (q y) (horizonObserverNormalize (Q.g (q y)) v (W (q y))) (horizonObserverNormalize (Q.g (q y)) v (W (q y)))=0
      rw [sc,←gQ,(Q.g (q y)).map_smul a v]
      change a • (Q.g (q y) v (a • v))=0
      rw [(Q.g (q y) v).map_smul a v,null,smul_zero,smul_zero]
    · intro u;exact gQ ▸ (kill u).2
  have metric:=the_full_material_spacetime_metric_of_one_true_positive_affine_angular_cocycle_is_its_original_screen_pulled_back_by_the_true_material_projection H up P B L zp gp ps bs bz bg (fun s x=>(pay s x).1) op (fun w hw=>(geom.1 w hw).1) geom.2 isom rad
  exact ⟨k,W,mk,wt,cx,P,B,h,man,zp,gp,ps,positive,isom,qs,seeds,pay,bs,bz,bg,op,us,sh,sl,co,⟨geom.1,geom.2,metric⟩,hm⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_true_single_component_of_the_original_section_owns_its_whole_actual_immersed_null_sheet_with_its_metric_equal_to_the_original_positive_screen_and_its_entire_smooth_stationary_time
