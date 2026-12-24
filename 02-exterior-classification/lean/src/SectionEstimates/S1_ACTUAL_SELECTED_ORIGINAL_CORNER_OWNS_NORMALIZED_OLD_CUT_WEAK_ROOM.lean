import TOD4_TOD5_S1_ACTUAL_SELECTED_CORNER_NORMALIZED_POSITIVE_ROOM_FROM_SAME_ORIGINAL_SIDE_R4
import TOD4_TOD5_S1_ACTUAL_SELECTED_CORNER_BUILD_NATIVE_NORMALIZED_PRODUCT_FRAME_R3_B
import TOD4_TOD5_S1_ACTUAL_SELECTED_POSITIVE_ROOM_PRODUCES_ITS_OWN_REAL_WEAK_CUT_HEIGHT_R2
import TOD4_TOD5_S1_ACTUAL_VISIBLE_WEAK_HEIGHT_EXTENDS_TO_ITS_TRUE_COLLAPSED_CORNER_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The same selected corner of the raw exterior, the same two
original null sheets, and the same distinguished old-cut component
in one actual retained Lorentz chart. The height really selects the
old cut where it lies strictly inside the actual visible interval. -/
structure ActualS1OriginalNormalizedCornerWeakRoom
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (a : H.outside) where
  A : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel
  hi : SpaceModel→ℝ
  lo : SpaceModel→ℝ
  f : SpaceModel→ℝ
  u : SpaceModel
  v : SpaceModel
  U : Set (SpaceModel×ℝ)
  Uo : IsOpen U
  normal : ∀ x y,chartB (coordTensor H.g p) (extChartAt STModel p p) (A x) (A y)=
    -x.1*y.1+inner ℝ x.2 y.2
  future : ChartTimelike (coordTensor H.g p) (writtenTime H.timeDirection p)
    (extChartAt STModel p p) (A (1,0))
  l0 : lo 0=0
  h0 : hi 0=0
  f0 : f 0=0
  fc : ContinuousAt f 0
  lc : ContDiffAt ℝ 1 lo 0
  hc : ContDiffAt ℝ 1 hi 0
  froom : ∀ᶠ x in 𝓝 (0:SpaceModel),lo x<hi x→ContinuousAt f x
  hu : ‖u‖=1
  hv : ‖v‖=1
  uv : u≠v
  hD : HasFDerivAt hi (innerSL ℝ u) (0:SpaceModel)
  lD : HasFDerivAt lo (innerSL ℝ v) (0:SpaceModel)
  read : ∀ y∈U,let q := (extChartAt STModel p).symm ((extChartAt STModel p p)+A (y.2,y.1))
    (q∈H.outside ↔ lo y.1<y.2∧y.2<hi y.1) ∧
    (q∈H.HplusClosed ↔ y.2=hi y.1) ∧ (q∈H.HminusClosed ↔ y.2=lo y.1)
  chart : ∀ y∈U,(extChartAt STModel p p)+A (y.2,y.1)∈(extChartAt STModel p).target
  line : ∀ y : SpaceModel,∀ s t : ℝ,(y,s)∈U→(y,t)∈U→Icc s t⊆{t' : ℝ | (y,t')∈U}
  V : ∀ y∈U,ChartTimelike (coordTensor H.g p) (writtenTime H.timeDirection p)
    ((extChartAt STModel p p)+A (y.2,y.1)) (A (1,0))
  room : ∀ᶠ x in 𝓝 (0:SpaceModel),lo x<hi x→(x,lo x)∈U ∧ (x,hi x)∈U
  cut : ∀ᶠ x in 𝓝 (0:SpaceModel),lo x<hi x→lo x≤f x ∧ f x≤hi x ∧
    ∀ t∈Ioo (lo x) (hi x),∃ b : H.outside,
      b.val=(extChartAt STModel p).symm ((extChartAt STModel p p)+A (t,x)) ∧
      (b∈H.cutComponent a ↔ f x=t)

namespace ClassificationInput.OriginalOneSideCornerJetBox
variable [MeasurableSpace M] [BorelSpace M]
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

set_option maxHeartbeats 2200000 in
theorem actualS1_same_native_selected_corner_builds_own_normalized_weak_room
    (D : H.OriginalOneSideCornerJetBox p)
    (F : FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))))
    (a : H.outside) (Sa : a∈H.cutInExterior) :
    Nonempty (ActualS1OriginalNormalizedCornerWeakRoom H p a) := by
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
  obtain ⟨w,wC,wR⟩ := H.actualS1_same_original_selected_positive_room_builds_true_old_cut_weak_height
    a Sa p A z B U lo hi (lC.mono inter_subset_left) (hC.mono inter_subset_left)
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
    exact wR y
  refine ⟨⟨A,hi,lo,f,u,v,U,Uo,frm,vert,l0,h0,f0.trans l0,fc,lS',hS',froom,
    hu,hv,uv,hD,lD,R,C,L,V,room,Jcut⟩⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actualS1_same_native_selected_corner_builds_own_normalized_weak_room
