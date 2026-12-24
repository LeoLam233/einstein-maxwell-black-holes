import TOD6_HORIZON_ACTUAL_CORNER_SAME_BOX_WRITTEN_INVERSE_AFFINE_EXACT_R2
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_SPATIAL_READBACK_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

/-- Both actual continued null heights, and their exact true sheet
readings, extend to the closure of the same selected epigraph.
This statement does not identify the two possible labels over p. -/
theorem actualS1_same_selected_closed_corner_keeps_true_height_order_and_both_faces
    (D : H.OriginalOneSideCornerJetBox p) (side : Set M) (sideD : side⊆H.outside)
    (same : ∀ᶠ q in 𝓝 p,q∈side ↔
      D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel) <
        (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside) :
    let e := extChartAt STModel p
    let z := e p
    let w := fun q=>D.frame.symm (e q-z)
    ∀ᶠ q in 𝓝 p,q∈closure side→
      D.lowerSpatialContinuation (w q).2≤(w q).1 ∧ (w q).1≤D.upperSpatialContinuation (w q).2 ∧
      ((q∈H.HplusClosed ↔ (w q).1=D.upperSpatialContinuation (w q).2) ∧
       (q∈H.HminusClosed ↔ (w q).1=D.lowerSpatialContinuation (w q).2)) := by
  intro e z w
  let W := D.sameBoxOriginalWrittenToPhysical
  let T := originalCornerTransverseContinuousFrame D.axis D.unit_axis
  let R := originalCornerVerticalTrueRightInverse D.axis D.unit_axis
  let η := fun q=>W.symm q
  let X := fun q=>T (η q).1
  let a := fun q=>((η q).2,X q)
  have p0 : W 0=p := D.same_box_original_written_to_physical_zero.2
  have S0 : (0:((OriginalCornerTransversePlane D.axis × ℝ) × ℝ))∈W.source :=
    D.same_box_original_written_to_physical_zero.1
  have pT : p∈W.target := (congrArg (fun q : M=>q∈W.target) p0).mp (W.map_source S0)
  have η0 : η p=0 := (congrArg η p0).symm.trans (W.left_inv S0)
  have a0 : a p=(0:ℝ × SpaceModel) := by
    change ((η p).2,T (η p).1)=0
    rw [η0]
    exact Prod.ext rfl T.map_zero
  have x0 : X p=0 := by rw [show X p=(a p).2 from rfl,a0]; rfl
  have ac (q : M) (Q : q∈W.target) : ContinuousAt a q := by
    have S := W.symm.continuousOn.continuousAt (W.open_target.mem_nhds Q)
    exact S.snd.prodMk (T.continuous.continuousAt.comp S.fst)
  have xc (q : M) (Q : q∈W.target) : ContinuousAt X q := (ac q Q).snd
  have read (q : M) : a q=w q := by
    have E := D.actual_corner_same_box_written_inverse_affine_exact q
    have F : D.sameBoxOriginalSpatialTimeFrame (η q) = e q-z := by
      change D.sameBoxOriginalSpatialTimeFrame (W.symm q) = _
      rw [E,ContinuousLinearEquiv.apply_symm_apply]
    change ((η q).2,T (η q).1)=D.frame.symm (e q-z)
    rw [←F,D.same_box_original_spatial_time_frame_reads_coordinates,D.frame.symm_apply_apply]
    rfl
  have split (q : M) : R (X q)=(((η q).1.1:SpaceModel),(η q).1.2) := by
    change R (((η q).1.1:SpaceModel)+(η q).1.2 • D.axis)=_
    exact original_corner_vertical_true_right_inverse_at_original_axis_split D.axis D.unit_axis (η q).1.1 (η q).1.2
  let B := Ioo (-D.d) D.d ×ˢ ball (0:SpaceModel) D.R
  let V : Set OriginalCornerVerticalDomain := D.room∩(ball (0:SpaceModel) D.v ×ˢ Iio D.top)
  have Bn : B∈𝓝 (a p) := by
    rw [a0]
    exact (isOpen_Ioo.prod isOpen_ball).mem_nhds
      (show (0:ℝ × SpaceModel)∈B from ⟨⟨neg_lt_zero.mpr D.d_pos,D.d_pos⟩,mem_ball_self D.R_pos⟩)
  have Vn : V∈𝓝 (R (X p)) := by
    rw [x0,map_zero]
    exact (D.room_open.inter (isOpen_ball.prod isOpen_Iio)).mem_nhds
      (show (0:OriginalCornerVerticalDomain)∈V from ⟨D.room0,mem_ball_self D.v_pos,D.top_pos⟩)
  have near : ∀ᶠ q in 𝓝 p,q∈W.target ∧ a q∈B ∧ R (X q)∈V ∧
      (q∈side→X q∈D.physicalSpatialJetWindow) := by
    filter_upwards [W.open_target.mem_nhds pT,(ac p pT).tendsto.eventually Bn,
      (R.continuous.continuousAt.comp (xc p pT)).tendsto.eventually Vn,same] with q Q B' V' S
    refine ⟨Q,B',V',fun A=>?_⟩
    change R (X q)∈D.room ∩ originalWedgeEpigraph D.lip (ball 0 D.v) D.top
    refine ⟨V'.1,V'.2.1,?_,V'.2.2⟩
    rw [split]
    exact (S.1 A).1
  obtain ⟨O,ON,Oo,pO⟩ := mem_nhds_iff.mp near
  have ext (q : M) (Q : q∈O) (A : q∈closure side) :
      X q∈closure D.physicalSpatialJetWindow := by
    have : NeBot (𝓝[side] q) := mem_closure_iff_nhdsWithin_neBot.mp A
    have ht : Tendsto X (𝓝[side] q) (𝓝 (X q)) :=
      (xc q (ON Q).1).tendsto.mono_left nhdsWithin_le_nhds
    have hW : ∀ᶠ y in 𝓝[side] q,X y∈D.physicalSpatialJetWindow := by
      filter_upwards [(show ∀ᶠ y in 𝓝 q,y∈O from Oo.mem_nhds Q).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with y Y S
      exact (ON Y).2.2.2 S
    exact mem_closure_of_tendsto ht hW
  have conts (x : SpaceModel) (Y : R x∈D.room) :
      ContinuousAt D.upperSpatialContinuation x ∧ ContinuousAt D.lowerSpatialContinuation x := by
    have L := R.continuous.continuousAt (x:=x)
    have I := D.room_open.mem_nhds Y
    exact ⟨(((D.jp_smooth.contDiffAt I).continuousAt).comp L).fst,
      (((D.jq_smooth.contDiffAt I).continuousAt).comp L).fst⟩
  have phy (q : M) (Q : q∈O) : e.symm (z+D.frame (a q))=q :=
    (D.same_box_original_written_to_physical_exact (η q)).symm.trans (W.right_inv (ON Q).1)
  filter_upwards [Oo.mem_nhds pO] with q Q A
  have j : X q∈closure D.physicalSpatialJetWindow := ext q Q A
  have : NeBot (𝓝[D.physicalSpatialJetWindow] (X q)) := mem_closure_iff_nhdsWithin_neBot.mp j
  have reads : ∀ᶠ x in 𝓝[D.physicalSpatialJetWindow] (X q),
      D.upperSpatialContinuation x=D.bPlus x ∧ D.lowerSpatialContinuation x=D.bMinus x := by
    filter_upwards [self_mem_nhdsWithin] with x U
    have I := D.physical_spatial_jet_window_matches_both_original_jets x U
    have B := original_corner_vertical_true_right_inverse_reads_same_spatial D.axis D.unit_axis x
    have P := congrArg Prod.fst I.1.2
    have K := congrArg Prod.fst I.2.2
    exact ⟨P.trans (congrArg D.bPlus B),K.trans (congrArg D.bMinus B)⟩
  obtain ⟨PU,QU⟩ := conts (X q) (ON Q).2.2.1.1
  have PE : D.upperSpatialContinuation (X q)=D.bPlus (X q) :=
    tendsto_nhds_unique (PU.tendsto.mono_left nhdsWithin_le_nhds)
      ((D.bpLip.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (reads.mono fun _ S=>S.1.symm))
  have QE : D.lowerSpatialContinuation (X q)=D.bMinus (X q) :=
    tendsto_nhds_unique (QU.tendsto.mono_left nhdsWithin_le_nhds)
      ((D.bqLip.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (reads.mono fun _ S=>S.2.symm))
  let _ : NeBot (𝓝[side] q) := mem_closure_iff_nhdsWithin_neBot.mp A
  have near : ∀ᶠ y in 𝓝[side] q,D.bMinus (X y)≤(a y).1 ∧ (a y).1≤D.bPlus (X y) := by
    filter_upwards [(Oo.eventually_mem Q).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y Y Z
    have R := (D.actual (a y) (ON Y).2.1).1
    rw [phy y Y] at R
    have E := R.mp (sideD Z)
    exact ⟨E.1.le,E.2.le⟩
  have Hc : ContinuousAt (fun y=>(a y).1) q := (ac q (ON Q).1).fst
  have Lc : ContinuousAt (D.bMinus ∘ X) q := D.bqLip.continuous.continuousAt.comp (xc q (ON Q).1)
  have Uc : ContinuousAt (D.bPlus ∘ X) q := D.bpLip.continuous.continuousAt.comp (xc q (ON Q).1)
  have L : D.bMinus (X q)≤(a q).1 := le_of_tendsto_of_tendsto
    (Lc.tendsto.mono_left nhdsWithin_le_nhds) (Hc.tendsto.mono_left nhdsWithin_le_nhds) (near.mono fun _ Z=>Z.1)
  have U : (a q).1≤D.bPlus (X q) := le_of_tendsto_of_tendsto
    (Hc.tendsto.mono_left nhdsWithin_le_nhds) (Uc.tendsto.mono_left nhdsWithin_le_nhds) (near.mono fun _ Z=>Z.2)
  have eqQ := phy q Q
  have C := D.actual (a q) (ON Q).2.1
  change (_ ∧ (e.symm (z+D.frame (a q))∈H.HplusClosed ↔ (a q).1=D.bPlus (X q)) ∧
    (e.symm (z+D.frame (a q))∈H.HminusClosed ↔ (a q).1=D.bMinus (X q))) at C
  rw [eqQ] at C
  rw [←read q]
  exact ⟨QE.symm ▸ L,PE.symm ▸ U,C.2.1.trans (by rw [PE]),C.2.2.trans (by rw [QE])⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actualS1_same_selected_closed_corner_keeps_true_height_order_and_both_faces


