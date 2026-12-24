import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_CONTINUED_GAP_POSITIVE_GERM_R4
import TOD6_HORIZON_ACTUAL_CORNER_EXTENDED_GAP_SAME_LIP_SIGN_R4
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_EXACT_ABOVE_LIP_VALUE_READ

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

theorem same_box_continued_gap_has_original_side_sign_on_common_cylinder
    (D : H.OriginalOneSideCornerJetBox p) :
    ∃ v > (0:ℝ), ∃ c > (0:ℝ), ∀ y : OriginalCornerTransversePlane D.axis, y ∈ ball 0 v →
        ∀ t ∈ Ioo (-c) c,
          let x := (y:SpaceModel)+t • D.axis
          (0 < D.actualContinuationGap x ↔ D.lip (y:SpaceModel) < t) ∧
          ((D.lip (y:SpaceModel) < t) →
            D.upperSpatialContinuation x = D.bPlus x ∧ D.lowerSpatialContinuation x = D.bMinus x) := by
  let V := OriginalCornerTransversePlane D.axis
  let T := originalCornerTransverseContinuousFrame D.axis D.unit_axis
  let A : V →L[ℝ] SpaceModel := V.subtypeL
  let B : V × ℝ → OriginalCornerVerticalDomain := fun w => (A w.1,w.2)
  have hB : Continuous B := (A.continuous.comp continuous_fst).prodMk continuous_snd
  have hB0 : B 0 = 0 := by simp [B]
  have hRoom : ∀ᶠ w : V × ℝ in 𝓝 0, B w ∈ D.room := by
    apply (hB.continuousAt : ContinuousAt B 0).tendsto.eventually
    rw [hB0]
    exact D.room_open.mem_nhds D.room0
  have hT : Tendsto T (𝓝 (0:V × ℝ)) (𝓝 (0:SpaceModel)) := by
    simpa only [map_zero] using (T.continuous.continuousAt : ContinuousAt T (0:V × ℝ)).tendsto
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp
    (hRoom.and (hT.eventually D.same_box_continued_gap_positive_derivative_near_origin))
  let c := min (r/2) (D.top/2)
  have hc : 0 < c := lt_min (half_pos hr) (half_pos D.top_pos)
  have hcr : c < r := (min_le_left ..).trans_lt (half_lt_self hr)
  have hct : c < D.top := (min_le_right ..).trans_lt (half_lt_self D.top_pos)
  have hA : Tendsto A (𝓝 (0:V)) (𝓝 (0:SpaceModel)) := by
    simpa only [map_zero] using (A.continuous.continuousAt : ContinuousAt A (0:V)).tendsto
  have hLip : ContinuousAt D.lip (A (0:V)) := by
    simpa only [map_zero] using D.same_box_lip_and_time_contDiffAt.1.continuousAt
  have hLt : ∀ᶠ y : V in 𝓝 0, D.lip (A y) ∈ Ioo (-c) c := by
    apply (hLip.tendsto.comp (A.continuous.continuousAt : ContinuousAt A (0:V)).tendsto).eventually
    rw [map_zero,D.lip0]
    exact isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hc,hc⟩
  obtain ⟨v,hv,hV⟩ := Metric.mem_nhds_iff.mp
    (((hA.eventually (ball_mem_nhds _ D.v_pos)).and hLt).and (ball_mem_nhds (0:V) hc))
  refine ⟨v,hv,c,hc,?_⟩
  intro y hy t ht
  obtain ⟨⟨hyD,hyL⟩,hyC⟩ := hV hy
  have hSmall (s : ℝ) (hs : s ∈ Icc (-c) c) : (y,s) ∈ ball (0:V × ℝ) r := by
    apply mem_ball_zero_iff.mpr
    rw [Prod.norm_def]
    apply max_lt
    · exact (mem_ball_zero_iff.mp hyC).trans hcr
    · exact (abs_le.mpr hs).trans_lt hcr
  have hRoom' (s : ℝ) (hs : s ∈ Icc (-c) c) : ((y:SpaceModel),s) ∈ D.room :=
    (hR (hSmall s hs)).1
  have hDiff (s : ℝ) (hs : s ∈ Icc (-c) c) :
      DifferentiableAt ℝ D.actualContinuationGap ((y:SpaceModel)+s • D.axis) ∧
        0 < fderiv ℝ D.actualContinuationGap ((y:SpaceModel)+s • D.axis) D.axis :=
    (hR (hSmall s hs)).2
  let f := fun w : V × ℝ => D.actualContinuationGap (T w)
  have hVal := D.same_box_continued_height_values_on_lip (y:SpaceModel) hyD
    (hRoom' _ (Ioo_subset_Icc_self hyL))
  have hZero : f (y,D.lip (y:SpaceModel)) = 0 := by
    change D.upperSpatialContinuation ((y:SpaceModel)+D.lip y • D.axis) -
      D.lowerSpatialContinuation ((y:SpaceModel)+D.lip y • D.axis) = 0
    have hRval : originalCornerVerticalTrueRightInverse D.axis D.unit_axis
        ((y:SpaceModel)+D.lip y • D.axis) = ((y:SpaceModel),D.lip y) :=
      original_corner_vertical_true_right_inverse_at_original_axis_split D.axis D.unit_axis y (D.lip y)
    change (D.jp _).1 - (D.jq _).1 = 0
    rw [hRval,hVal.1,hVal.2,sub_self]
  have hC : ContinuousOn (fun s => f (y,s)) (Icc (-c) c) := by
    intro s hs
    have hL : ContinuousAt (fun l : ℝ => (y:SpaceModel) + l • D.axis) s :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hF : ContinuousAt (fun l : ℝ => D.actualContinuationGap ((y:SpaceModel)+l • D.axis)) s :=
      (hDiff s hs).1.continuousAt.tendsto.comp hL.tendsto
    exact hF.continuousWithinAt
  have hDer (s : ℝ) (hs : s ∈ Ioo (-c) c) :
      ∃ u > (0:ℝ), HasDerivAt (fun l => f (y,l)) u s := by
    have hd : HasDerivAt (fun l : ℝ => (y:SpaceModel)+l • D.axis) D.axis s := by
      simpa only [id_eq,one_smul] using (((hasDerivAt_id s).smul_const D.axis).const_add (y:SpaceModel))
    have hh := hDiff s (Ioo_subset_Icc_self hs)
    exact ⟨_,hh.2,hh.1.hasFDerivAt.comp_hasDerivAt s hd⟩
  have hSign := original_corner_extended_gap_same_lip_exact_sign f (fun y => D.lip (y:SpaceModel))
    y (-c) c hyL hZero hC hDer t ht
  exact ⟨hSign.1,fun h => D.same_box_both_continuations_read_original_above_exact_lip y hyD t
    (hRoom' t (Ioo_subset_Icc_self ht)) h (ht.2.trans hct)⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_continued_gap_has_original_side_sign_on_common_cylinder
