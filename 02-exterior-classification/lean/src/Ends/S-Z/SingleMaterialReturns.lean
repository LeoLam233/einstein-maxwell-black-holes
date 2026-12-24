import C30RSeatEndsPhysicalClockSeedData
import C30RSeatEndsNativeAffineGerms
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- On a genuine one-sign component of the original R20 section the entire
positive affine stationary cocycle is jointly smooth in physical time and
angle in precisely the atlas in which the actual angle metric is preserved.
The recipient and its true affine parameters are obtained, rather than
assumed to be smooth. The affine isometry acts by r ↦ b₁ + r/b₂. -/
theorem the_same_raw_finite_section_selects_one_jointly_smooth_normalized_physical_launch_at_each_angular_label_and_all_its_true_stationary_affine_returns
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)):
    let C:=c.val;let Q:=if up then H else H.horizonTimeReverse
    let q:=fun x:C=>x.val.val.point;let e:=orientedStationaryTime up
    ∃(v:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(W:(p:M)→TVec p),
       H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) v ∧
       (∀x:edgeOf R.sectionSet,FutureTimelike Q.g Q.timeDirection x.val.point (W x.val.point)) ∧
       let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (v x.val).2.2 (W (q x)))
       ∃(chart:ChartedSpace (ℝ×ℝ) C)(P:ℝ→C→C)(B:ℝ→C→ℝ×ℝ),
       letI:ChartedSpace (ℝ×ℝ) C:=chart
       let I:=𝓘(ℝ,ℝ×ℝ);let γ:=H.actualOrdinarySectionForm q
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
       (∀x,B 0 x=(0,1)) ∧ (∀s t x,B (s+t) x=affinePairComposition (B s (P t x)) (B t x)) ∧
       ContMDiff (RModel.prod I) (RModel.prod RModel) ∞ (fun w:ℝ×C=>B w.1 w.2) ∧
       ∃A>0,∀s t:ℝ,A≤t-s→∀y,(B s (P (-s) y)).1<(B t (P (-t) y)).1:=by
  classical
  intro C Q q e
  obtain ⟨F,k,mk,fc,zf,gf,routes,dirs⟩:=one_original_R20_chart_gives_the_real_smooth_null_initial_values_and_the_same_stationary_angular_isometry_and_smooth_affine_recipient R
  obtain ⟨W,wt,comps⟩:=dirs up
  refine ⟨k,W,mk,wt,?_⟩
  intro L
  obtain ⟨chart,BX,P,man,written,zp,gp,ident,joint,times,pos,metric,physics,seed,localRec⟩:=comps c ord
  letI nativeChart:ChartedSpace (ℝ×ℝ) ↥C:=BX
  letI nativeMan:IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥C:=man
  obtain ⟨x,hc⟩:=c.property
  have comp:IsCompact C:=by
    change IsCompact c.val;rw [←hc]
    exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x).2.1
  letI :CompactSpace C:=isCompact_iff_compactSpace.mp comp
  have e2(s:ℝ):e (e s)=s:=stationary_oriented_time_squared up s
  have ez:e 0=0:=by cases up <;> simp [e,orientedStationaryTime]
  have en(s:ℝ):e (-s)= -(e s):=by cases up <;> simp [e,orientedStationaryTime]
  have eg(s t:ℝ):e (s+t)=e s+e t:=by cases up <;> simp [e,orientedStationaryTime,add_comm]
  have fixed(s:ℝ)(y:C):F s y.val∈C:=by
    have val:(P (e s) y).val=F s y.val:=(ident (e s) y).trans (congrArg (fun t:ℝ=>F t y.val) (e2 s))
    exact val ▸ (P (e s) y).property
  let P₀:=fun (s:ℝ)(y:C)=>(⟨F s y.val,fixed s y⟩:C)
  have agree(s:ℝ)(y:C):P₀ (e s) y=P s y:=Subtype.ext ((ident s y).symm)
  have inv(s:ℝ)(y:C):P (-s) (P s y)=y:=by rw [←gp,neg_add_cancel,zp]
  have rev(s:ℝ)(y:C):P s (P (-s) y)=y:=by rw [←gp,add_neg_cancel,zp]
  obtain ⟨d,raw,zero,law,reversed,A,ap,move⟩:=the_normalized_physical_drifts_on_every_original_compact_invariant_ordinary_region_give_one_measured_cocycle R F fc zf gf k mk routes C comp fixed up ord W wt
  let B:=fun (s:ℝ)(y:C)=>d (e s) (P s y)
  have actual(s:ℝ)(y:C):ActualAffineRead H (L (P s y)) (H.stationaryPhase (e s) (L y)) (B s y) ∧
       ∀a,ActualAffineRead H (L (P s y)) (H.stationaryPhase (e s) (L y)) a→a=B s y:=by
    have pay:=raw (e s) (P s y)
    change ActualAffineRead H (L (P s y)) (H.stationaryPhase (e s) (L (P₀ (-(e s)) (P s y)))) (B s y) ∧
      (∀ a, ActualAffineRead H (L (P s y)) (H.stationaryPhase (e s) (L (P₀ (-(e s)) (P s y)))) a → a = B s y) at pay
    rw [←en,agree,inv] at pay
    exact pay
  have lawB(s t:ℝ)(y:C):B (s+t) y=affinePairComposition (B s (P t y)) (B t y):=by
    have eq:=law (e s) (e t) y
    change d (e s+e t) (P₀ (e s+e t) y)=affinePairComposition (d (e s) (P₀ (e s) (P₀ (e t) y))) (d (e t) (P₀ (e t) y)) at eq
    rw [←eg,agree,agree,agree] at eq
    exact eq
  have obs(i:C):∃a:OriginalOneSheetWidePlane→ℝ×ℝ,ContDiffAt ℝ ∞ a 0 ∧
      ∀ᶠ w:OriginalOneSheetWidePlane in 𝓝 0,0<(a w).2 ∧ B w.1 ((chart i).symm w.2)=reverseRead (a w):=by
    obtain ⟨a,sm,vals⟩:=localRec i
    refine ⟨a,sm,?_⟩
    filter_upwards [vals] with w h
    let y: C:=(chart i).symm w.2
    have ok:ActualAffineRead Q (Q.stationaryPhase w.1 (L y)) (L (P w.1 y)) (a w):=h
    have eq:=reversed w.1 y (a w)
    change ActualAffineRead Q (Q.stationaryPhase w.1 (L y)) (L (P₀ (e w.1) y)) (a w) → reverseRead (a w)=d (e w.1) (P₀ (e w.1) y) at eq
    rw [agree] at eq
    exact ⟨ok.2.1,(eq ok).symm⟩
  refine ⟨BX,P,B,man,zp,gp,joint,pos,metric,physics,fun i=>by rw [(written i).1];exact ⟨(written i).2,seed i⟩,actual,fun y=>by change d (e 0) (P 0 y)=_;rw [ez,zp,zero],lawB,?_,A,ap,?_⟩
  · exact the_real_smooth_nonzero_physical_receiving_chart_germs_of_an_affine_cocycle_give_submanifold_regularities_at_all_real_times P times B (fun s y=>(actual s y).1.2.1) lawB chart written obs
  · intro s t gap y
    change (d (e s) (P s (P (-s) y))).1<(d (e t) (P t (P (-t) y))).1
    rw [rev,rev]
    exact move (e s) (e t) (by cases up <;> simp [e,orientedStationaryTime] at * <;> linarith) y
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_raw_finite_section_selects_one_jointly_smooth_normalized_physical_launch_at_each_angular_label_and_all_its_true_stationary_affine_returns
