import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_ONE_SIDE_JET_BOX
import TOD6_HORIZON_ACTUAL_CORNER_CONTINUED_SPATIAL_HEIGHT_SAME_LIP_JET_R2
import TOD6_HORIZON_ACTUAL_CORNER_SAME_LIP_OPEN_SIDE_CLOSURE_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

def physicalSpatialJetWindow (B : H.OriginalOneSideCornerJetBox p) : Set SpaceModel :=
  originalCornerVerticalTrueRightInverse B.axis B.unit_axis ⁻¹'
    (B.room ∩ originalWedgeEpigraph B.lip (ball (0:SpaceModel) B.v) B.top)

def upperSpatialContinuation (B : H.OriginalOneSideCornerJetBox p) (x : SpaceModel) : ℝ :=
  (B.jp (originalCornerVerticalTrueRightInverse B.axis B.unit_axis x)).1

def lowerSpatialContinuation (B : H.OriginalOneSideCornerJetBox p) (x : SpaceModel) : ℝ :=
  (B.jq (originalCornerVerticalTrueRightInverse B.axis B.unit_axis x)).1

omit [MeasurableSpace M] [BorelSpace M] in theorem physical_spatial_jet_window_actual_open (B : H.OriginalOneSideCornerJetBox p) :
    IsOpen B.physicalSpatialJetWindow := by
  let U := ball (0:SpaceModel) B.v
  have hLip : LipschitzOnWith B.K B.lip (closedBall (0:SpaceModel) B.v) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro x hx y hy
    simpa only [dist_eq_norm,Real.norm_eq_abs] using B.lipBound x hx y hy
  have hC : ContinuousOn B.lip U := hLip.continuousOn.mono ball_subset_closedBall
  let V : Set OriginalCornerVerticalDomain := Prod.fst ⁻¹' U
  let Z := fun x : OriginalCornerVerticalDomain => (B.lip x.1,x.2)
  have hV : IsOpen V := isOpen_ball.preimage continuous_fst
  have hZ : ContinuousOn Z V :=
    (hC.comp continuous_fst.continuousOn (fun _ h => h)).prodMk continuous_snd.continuousOn
  have hSep : IsOpen {w : ℝ × ℝ | w.1 < w.2} := isOpen_lt continuous_fst continuous_snd
  have hEq : originalWedgeEpigraph B.lip U B.top =
      (V ∩ Z ⁻¹' {w : ℝ × ℝ | w.1 < w.2}) ∩ {w : OriginalCornerVerticalDomain | w.2 < B.top} := by
    ext w
    change (w.1 ∈ U ∧ B.lip w.1 < w.2 ∧ w.2 < B.top) ↔
      (w.1 ∈ U ∧ B.lip w.1 < w.2) ∧ w.2 < B.top
    tauto
  have hOpen : IsOpen (originalWedgeEpigraph B.lip U B.top) := by
    rw [hEq]
    exact (hZ.isOpen_inter_preimage hV hSep).inter (isOpen_lt continuous_snd continuous_const)
  exact (B.room_open.inter hOpen).preimage (originalCornerVerticalTrueRightInverse B.axis B.unit_axis).continuous

omit [MeasurableSpace M] [BorelSpace M] in theorem zero_mem_closure_physical_spatial_jet_window (B : H.OriginalOneSideCornerJetBox p) :
    (0:SpaceModel) ∈ closure B.physicalSpatialJetWindow := by
  let R := originalCornerVerticalTrueRightInverse B.axis B.unit_axis
  let v := fun t : ℝ => t • B.axis
  let η := fun t : ℝ => ((0:SpaceModel),t)
  have hη : ContinuousAt η 0 := continuousAt_const.prodMk continuousAt_id
  have hRoom : ∀ᶠ t : ℝ in 𝓝[>] 0, η t ∈ B.room :=
    ((hη.tendsto.eventually (B.room_open.mem_nhds B.room0)).filter_mono nhdsWithin_le_nhds)
  have hTop : ∀ᶠ t : ℝ in 𝓝[>] 0, t < B.top :=
    nhdsWithin_le_nhds (Iio_mem_nhds B.top_pos)
  have hv : ContinuousAt v 0 := continuousAt_id.smul continuousAt_const
  have hv' : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (0:SpaceModel)) := by
    simpa only [v,id_eq,zero_smul] using hv.tendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto hv'
  filter_upwards [hRoom,hTop,self_mem_nhdsWithin] with t ht hTop' ht0
  have hR : R (v t) = η t := by
    have h := original_corner_vertical_true_right_inverse_at_original_axis_split B.axis B.unit_axis
      (0:OriginalCornerTransversePlane B.axis) t
    simpa only [v,η,Submodule.coe_zero,zero_add] using h
  change R (v t) ∈ B.room ∩ originalWedgeEpigraph B.lip (ball (0:SpaceModel) B.v) B.top
  rw [hR]
  exact ⟨ht,mem_ball_self B.v_pos,by simpa only [η,B.lip0] using (show 0 < t from ht0),hTop'⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.physical_spatial_jet_window_actual_open
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.zero_mem_closure_physical_spatial_jet_window
