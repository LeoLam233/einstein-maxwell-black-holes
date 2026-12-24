import TOD4_TOD5_S1_ACTUAL_SELECTED_ORIGINAL_CORNER_OWNS_NORMALIZED_OLD_CUT_WEAK_ROOM
import TOD4_TOD5_S1_ACTUAL_SELECTED_POSITIVE_ROOM_KEEPS_THE_ONE_RETAINED_OLD_CUT_SIDES_R2
import TOD4_TOD5_S1_ACTUAL_NORMALIZED_SELECTED_WEDGE_READS_TRUE_CLOSED_LABELLED_FACES_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]


namespace ClassificationInput.OriginalOneSideCornerJetBox
variable [MeasurableSpace M] [BorelSpace M]
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

set_option maxHeartbeats 2200000 in
theorem actualS1_same_true_selected_corner_builds_one_weak_graph_reading_its_closed_faces_and_old_sides
    (D : H.OriginalOneSideCornerJetBox p) (side : Set M) (sideD : side⊆H.outside)
    (same : ∀ᶠ q in 𝓝 p,q∈side ↔
      D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel) <
        (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside)
    (F : FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))))
    (a : H.outside) (S0 : ActualS1RetainedOriginalSides H a) :
    ∃ K : ActualS1OriginalNormalizedCornerWeakRoom H p a,
      (let e := extChartAt STModel p
       let w := fun q=>K.A.symm (e q-e p)
       ∀ᶠ q in 𝓝 p,q∈closure side→
         K.lo (w q).2≤(w q).1 ∧ (w q).1≤K.hi (w q).2 ∧
         (q∈H.HplusClosed ↔ (w q).1=K.hi (w q).2) ∧
         (q∈H.HminusClosed ↔ (w q).1=K.lo (w q).2) ∧
         ((q∈H.HplusClosed ∧ q∉H.HminusClosed) ∨ (q∈H.HminusClosed ∧ q∉H.HplusClosed)→
           K.lo (w q).2<K.hi (w q).2)) ∧
      ∀ᶠ x in 𝓝 (0:SpaceModel),K.lo x<K.hi x→
        ∀ t∈Ioo (K.lo x) (K.hi x),∃ b : H.outside,
          b.val=(extChartAt STModel p).symm ((extChartAt STModel p p)+K.A (t,x)) ∧
          (t<K.f x→b∈S0.past) ∧ (K.f x<t→b∈S0.future) := by
  obtain ⟨A,k,k0,keep,vert,frm⟩ :=
    D.actualS1_selected_original_corner_has_normalized_product_frame_along_same_vertical F
  obtain ⟨J,d,u,v,hu,hv,uv,track,hD,lD⟩ :=
    D.actualS1_same_selected_corner_two_normalized_height_gradients_are_distinct_unit A k k0 keep frm
  let lo := fun x=>k*D.lowerSpatialContinuation (J.symm x)+d (J.symm x)
  let hi := fun x=>k*D.upperSpatialContinuation (J.symm x)+d (J.symm x)
  let e := extChartAt STModel p
  let z := e p
  obtain ⟨l0,h0,lS,hS,U,Uo,R,C,L,V,room⟩ :=
    D.actualS1_same_selected_corner_positive_gap_pays_normalized_physical_room A k k0 J d track vert
  have lS' : ContDiffAt ℝ 1 lo (0:SpaceModel) := lS.of_le (by simp)
  have hS' : ContDiffAt ℝ 1 hi (0:SpaceModel) := hS.of_le (by simp)
  obtain ⟨W,Wgood,Wo,W0⟩ := _root_.mem_nhds_iff.mp ((lS'.eventually (by decide)).and
    ((hS'.eventually (by decide)).and room))
  let B := W∩{x : SpaceModel | lo x<hi x}
  have lC : ContinuousOn lo W := fun x X=>(Wgood X).1.continuousAt.continuousWithinAt
  have hC : ContinuousOn hi W := fun x X=>(Wgood X).2.1.continuousAt.continuousWithinAt
  have Bo : IsOpen B := (lC.prodMk hC).isOpen_inter_preimage Wo (isOpen_lt continuous_fst continuous_snd)
  have be (x : SpaceModel) (X : x∈B) : (x,lo x)∈U ∧ (x,hi x)∈U :=
    (Wgood X.1).2.2 X.2
  have hw : ∀ᶠ x in 𝓝 (0:SpaceModel),lo x<hi x→x∈B :=
    (Wo.eventually_mem W0).mono (fun _ X G=>⟨X,G⟩)
  obtain ⟨w,wC,wR⟩ := H.actualS1_same_selected_positive_room_builds_weak_height_for_the_retained_original_sides
    a S0 p A z B U lo hi (lC.mono inter_subset_left) (hC.mono inter_subset_left)
    (fun x X=>X.2.le) be L C (fun y Y L H=>(R y Y).1.mpr ⟨L,H⟩) V
  obtain ⟨f,fw,f0,fc,froom⟩ := Tod4.actualS1_same_local_visible_weak_height_extends_continuously_to_its_collapsed_corner
    (0:SpaceModel) B Bo lo hi lS'.continuousAt hS'.continuousAt (h0.trans l0.symm) hw w wC
    (fun x=>⟨(wR x).1,(wR x).2.1⟩)
  have Jcut : ∀ᶠ x in 𝓝 (0:SpaceModel),lo x<hi x→lo x≤f x ∧ f x≤hi x ∧
      ∀ t∈Ioo (lo x) (hi x),∃ b : H.outside,b.val=e.symm (z+A (t,x)) ∧
        (b∈H.cutComponent a ↔ f x=t) := by
    filter_upwards [hw] with x X G
    let y : B := ⟨x,X G⟩
    have Y : f x=w y := fw y
    rw [Y]
    refine ⟨(wR y).1,(wR y).2.1,fun t T=>?_⟩
    obtain ⟨b,R,Q,_,_⟩ := (wR y).2.2 t T
    exact ⟨b,R,Q⟩
  let K : ActualS1OriginalNormalizedCornerWeakRoom H p a :=
    ⟨A,hi,lo,f,u,v,U,Uo,frm,vert,l0,h0,f0.trans l0,fc,lS',hS',froom,
      hu,hv,uv,hD,lD,R,C,L,V,room,Jcut⟩
  refine ⟨K,?_,?_⟩
  · exact D.actualS1_same_normalized_selected_closed_wedge_reads_actual_order_and_ordinary_gap
      side sideD same A k k0 J d track
  · filter_upwards [hw] with x X G t T
    let y : B := ⟨x,X G⟩
    have Y : f x=w y := fw y
    obtain ⟨b,R,_,L,H⟩ := (wR y).2.2 t T
    refine ⟨b,R,?_⟩
    change (t<f x→b∈S0.past) ∧ (f x<t→b∈S0.future)
    rw [Y]
    exact ⟨L,H⟩


end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actualS1_same_true_selected_corner_builds_one_weak_graph_reading_its_closed_faces_and_old_sides
