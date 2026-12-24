import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_CENTER_NULL_NORMALS_R2
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_SPATIAL_READBACK_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

set_option maxHeartbeats 1000000 in
/-- One strictly inward physical constant vector at the two
actual faces of the same selected corner, with uniform native
price in a full neighborhood of its base tip. Its time entry
is the exact midpoint of the original two transverse slopes. -/
theorem actualS1_same_native_corner_spatial_axis_with_midclock_is_inward_to_both_faces
    (D : H.OriginalOneSideCornerJetBox p) :
    let lo := D.lowerSpatialContinuation
    let hi := D.upperSpatialContinuation
    let a := fderiv ℝ lo 0 D.axis
    let b := fderiv ℝ hi 0 D.axis
    let m := (a+b)/2
    0<b-a ∧ 0<D.lowerLipCovector (D.frame (m,D.axis)) ∧
      0< -D.upperLipCovector (D.frame (m,D.axis)) ∧
      ∃ ε>0,∀ᶠ x in 𝓝 (0:SpaceModel),
        ε≤m-fderiv ℝ lo x D.axis ∧ ε≤fderiv ℝ hi x D.axis-m := by
  intro lo hi a b m
  obtain ⟨P,Q⟩ := D.same_box_center_continuations_have_original_first_jet
  have pj : originalCornerAmbientConormal D.frame (fderiv ℝ hi 0)=D.upperLipCovector := by
    change originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)=_
    rw [P.2]
    rfl
  have qj : originalCornerAmbientConormal D.frame (fderiv ℝ lo 0)=D.lowerLipCovector := by
    change originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)=_
    rw [Q.2]
    rfl
  have uh (s : ℝ) : D.upperLipCovector (D.frame (s,D.axis))=s-b := by
    rw [←pj]
    change originalCornerCommonBoxConormal (fderiv ℝ hi 0) (D.frame.symm (D.frame (s,D.axis)))=s-b
    rw [D.frame.symm_apply_apply]
    rfl
  have lh (s : ℝ) : D.lowerLipCovector (D.frame (s,D.axis))=s-a := by
    rw [←qj]
    change originalCornerCommonBoxConormal (fderiv ℝ lo 0) (D.frame.symm (D.frame (s,D.axis)))=s-a
    rw [D.frame.symm_apply_apply]
    rfl
  have Hlt := D.same_box_center_actual_normal_data.2.2.1
  have E : a<b := by
    rw [uh 0,lh 0] at Hlt
    linarith only [Hlt]
  have M : m=(a+b)/2 := rfl
  refine ⟨sub_pos.mpr E,?_,?_,?_⟩
  · rw [lh]
    linarith only [E,M]
  · rw [uh]
    linarith only [E,M]
  have PS : ContDiffAt ℝ 1 hi 0 := P.1.of_le (by simp)
  have QS : ContDiffAt ℝ 1 lo 0 := Q.1.of_le (by simp)
  obtain ⟨O,OO,Oo,O0⟩ := _root_.mem_nhds_iff.mp ((PS.eventually (by decide)).and (QS.eventually (by decide)))
  have pS : ContDiffOn ℝ 1 hi O := fun x X=>(OO X).1.contDiffWithinAt
  have qS : ContDiffOn ℝ 1 lo O := fun x X=>(OO X).2.contDiffWithinAt
  have BC : ContinuousAt (fun x=>fderiv ℝ hi x D.axis) 0 :=
    (((pS.fderiv_of_isOpen Oo (m:=0) (by simp)).continuousOn).continuousAt (Oo.mem_nhds O0)).clm_apply continuousAt_const
  have AC : ContinuousAt (fun x=>fderiv ℝ lo x D.axis) 0 :=
    (((qS.fderiv_of_isOpen Oo (m:=0) (by simp)).continuousOn).continuousAt (Oo.mem_nhds O0)).clm_apply continuousAt_const
  let ε := (b-a)/4
  have e0 : 0<ε := by dsimp [ε]; linarith only [E]
  have L0 : ε<m-a := by dsimp only [ε]; linarith only [E,M]
  have H0 : ε<b-m := by dsimp only [ε]; linarith only [E,M]
  have PL : ∀ᶠ x in 𝓝 (0:SpaceModel),ε<m-fderiv ℝ lo x D.axis :=
    (continuousAt_const.sub AC).tendsto.eventually (Ioi_mem_nhds L0)
  have PH : ∀ᶠ x in 𝓝 (0:SpaceModel),ε<fderiv ℝ hi x D.axis-m :=
    (BC.sub continuousAt_const).tendsto.eventually (Ioi_mem_nhds H0)
  exact ⟨ε,e0,(PL.and PH).mono (fun _ Q=>⟨Q.1.le,Q.2.le⟩)⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actualS1_same_native_corner_spatial_axis_with_midclock_is_inward_to_both_faces
