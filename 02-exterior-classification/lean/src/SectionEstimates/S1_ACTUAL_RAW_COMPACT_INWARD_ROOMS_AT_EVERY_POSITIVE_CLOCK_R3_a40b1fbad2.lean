import TOD4_TOD5_S1_ACTUAL_ONE_PHYSICAL_INWARD_FIELD_PRODUCES_ITS_COMPACT_TRUE_FLOW_WITH_SIGNED_LOCAL_INVERSE_R3
import TOD4_TOD5_S1_ACTUAL_TRUE_SIGNED_NATIVE_FLOW_INVERSE_IS_ONE_PHYSICAL_LOCAL_SMOOTH_DIFFEO_R2
import TOD4_TOD5_S1_ACTUAL_FINITE_ORIGINAL_INWARD_FLOW_ROOMS_EMBED_THE_SAME_COMPACT_LABEL_CARRIER_INSIDE_D_R6

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

/-- One physical inward room with the exact ambient signed return
extension of every positive clock. -/
structure ActualS1CompactInwardReturnRoom
    (H : ClassificationInput (M:=M) (S:=S))
    (O : Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)))
    (v : (x : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))→TVec x.point)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) where
  launch : ActualS1CompactInwardODELaunchRoom H O v l
  native : ∀ (t : ℝ) (T : t∈Ioc (0:ℝ) launch.r),∃ E : OpenPartialHomeomorph M M,
    ContMDiffOn STModel STModel ∞ E E.source ∧ ContMDiffOn STModel STModel ∞ E.symm E.target ∧
    ∀ x : launch.K,x.val.point∈E.source∧
      E x.val.point=(launch.b (x,⟨t,T.1.le,T.2⟩)).point

set_option maxHeartbeats 3300000 in
/-- The genuine same-side inward motion, read with its already
proved signed native fixed-time inverse, supplies an ambient
smooth forward/return diffeomorphism at every positive clock in
a compact launch room. All actual labels are retained in the lift. -/
theorem ClassificationInput.actualS1_actual_inward_field_produces_compact_original_rooms_with_ambient_return_extensions
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (O : Set L) (_Oo : IsOpen O) (v : (x : L)→TVec x.point)
      (l : L) (_lO : l∈O) (R : ActualS1OriginalInwardLabelRoom H l),
      let e := extChartAt STModel l.point
      let z := e l.point
      (∃ (A : SpaceTimeModel→SpaceTimeModel) (W : Set SpaceTimeModel),IsOpen W∧z∈W ∧
        ContDiffOn ℝ ∞ A W ∧ (fun y : L=>chartForward l.point y.point (v y))=ᶠ[𝓝 l]
          (fun y : L=>A (e y.point))) →
      (∀ y∈O∩R.U,∀ j,R.d j (e y.point)=0→
        0<fderiv ℝ (R.d j) (e y.point) (chartForward l.point y.point (v y))) →
      Nonempty (ActualS1CompactInwardReturnRoom H O v l) := by
  classical
  intro L O Oo v l lO R e z smooth inward
  obtain ⟨C,r,r0,Φ,T,b,Cc,CN,_,_,_,bc,init,read,inside,native,jet⟩ :=
    H.actualS1_actual_strict_inward_germ_produces_true_compact_labelled_flow_with_its_signed_local_inverse
      O Oo v l lO R smooth inward
  have paths (x : C) :
      ∃ P : ActualS1OriginalInwardODEPath H O v x.val r,P.b=(fun t=>b (x,t)) := by
    obtain ⟨P,E,_⟩ := H.actualS1_same_local_inward_launch_gives_its_original_all_chart_ode_path
      O v x.val l.point (fun t=>Φ (e x.val.point,t)) r r0 (fun t=>b (x,t))
      (bc.comp (continuous_const.prodMk continuous_id)) (init x)
      (fun t=>⟨(read (x,t)).1,inside (x,t)⟩)
      (fun t=>(read (x,t)).2) (fun t=>(jet x t).2)
    exact ⟨P,E⟩
  choose P PE using paths
  let A : ActualS1CompactInwardODELaunchRoom H O v l :=
    ⟨C,Cc,CN,r,r0,b,bc,P,fun x t=>congrFun (PE x) t⟩
  refine ⟨⟨A,?_⟩⟩
  intro t TT
  have t0 : 0<t := TT.1
  have tr : t≤r := TT.2
  obtain ⟨E,Cs,f,_,ES,IS⟩ := native t ⟨(neg_nonpos.mpr r0.le).trans t0.le,tr⟩
  obtain ⟨J,Js,_,JF,_,JS,JI⟩ :=
    actualS1_native_fixed_time_inverse_is_physical_open_smooth_diffeomorphism l.point E ES IS
  refine ⟨J,JS,JI,fun x=>?_⟩
  let a : Icc (0:ℝ) r := ⟨t,t0.le,tr⟩
  have src : x.val.point∈e.source := by
    have Y := (read (x,⟨0,le_rfl,r0.le⟩)).2.1
    rwa [init x] at Y
  have space : e x.val.point∈E.source := Cs ⟨x.val,x.property,rfl⟩
  have same : E (e x.val.point)=e (b (x,a)).point := by
    rw [f,(read (x,a)).2.2]
  have P : (b (x,a)).point∈e.source := (read (x,a)).2.1
  refine ⟨?_,?_⟩
  · rw [Js]
    exact ⟨⟨src,space⟩,by change E (e x.val.point)∈e.target; rw [same]; exact e.map_source P⟩
  · rw [JF,same,e.left_inv P]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_actual_inward_field_produces_compact_original_rooms_with_ambient_return_extensions
