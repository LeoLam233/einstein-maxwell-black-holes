import NULL_AREA_BOX_FRAME_R2
import NULL_AREA_BOX_CONE_R3
import CHRONOLOGY_ACTUAL_CENTERED_DATA_R3

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- A true centered product box in the original spacetime. The
explicit first coordinate is the future timelike vertical used
both in the Lipschitz past graph and in the signed flux identity. -/
theorem nullFlux_actual_box_with_chart
    (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g)
    (V : (x : M) → TVec x) (hVc : ContinuousDirection V)
    (hV : ∀ x, g x (V x) (V x) < 0) (p : M) :
    let z₀ := extChartAt STModel p p
    ∃ L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel, ∃ η : ℝ, ∃ hη : η^2 = 1,
      ∃ δ > 0,
        let X := Metric.ball (0 : ℝ × SpaceModel) δ
        let J := fluxBoxFrame η hη
        let Φ := chronologyActualFramePoint p L z₀ ∘ J
        MapsTo (fun b => z₀+L.symm (J b)) X (extChartAt STModel p).target ∧
        (∀ b ∈ X, chronologyActualFrameMetric g p L z₀ (J b) (J (1,0)) (J (1,0)) < 0 ∧
          chronologyActualFrameMetric g p L z₀ (J b) (J (1,0))
            (chronologyActualFrameDirection V p L z₀ (J b)) < 0) ∧
        Φ 0 = p ∧ ContinuousOn Φ X ∧ InjOn Φ X ∧
        (∀ U ⊆ X, IsOpen U → IsOpen (Φ '' U)) ∧
        ∀ x ∈ X, ∀ y ∈ X, x.1 < y.1 →
          ‖y.2-x.2‖ < δ*(y.1-x.1) → TimelikePiece g V (Φ x) (Φ y) := by
  let e := extChartAt STModel p
  let z₀ := e p
  obtain ⟨L,η,hη,_,hfuture⟩ := chronologyActualCenter_frameAndFuture g hL V hV p
  let J := fluxBoxFrame η hη
  let O := (fun z : SpaceTimeModel => z₀ + L.symm z) ⁻¹' e.target
  let B := chronologyActualFrameMetric g p L z₀
  let W := chronologyActualFrameDirection V p L z₀
  have ho : IsOpen O := (isOpen_extChartAt_target p).preimage (continuous_const.add L.symm.continuous)
  have hz₀ : (0:SpaceTimeModel) ∈ O := by
    change z₀+L.symm 0 ∈ e.target
    rw [map_zero,add_zero]
    exact mem_extChartAt_target p
  let C := {zw : SpaceTimeModel × SpaceTimeModel |
    zw.1 ∈ O ∧ B zw.1 zw.2 zw.2 < 0 ∧ B zw.1 zw.2 (W zw.1) < 0}
  have hC : IsOpen C := chronologyWrittenStrictCone_open B W O ho
    (chronologyFixedFrame_actualDirection_continuous V hVc p L z₀)
    (fun i j => (chronologyFixedFrame_actualCoefficients_smooth g hg p L z₀
      (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)).continuousOn)
  have hj : J (1,0) = chronologyFixedTimeVector η := fluxBoxFrame_vertical η hη
  have hc₀ : ((0:SpaceTimeModel), J (1,0)) ∈ C := by
    change (0:SpaceTimeModel) ∈ O ∧ B 0 (J (1,0)) (J (1,0)) < 0 ∧
      B 0 (J (1,0)) (W 0) < 0
    rw [hj]
    exact ⟨hz₀,hfuture⟩
  obtain ⟨r,hr,hrect⟩ := chronologyWrittenOpen_rectangular hC hc₀
  let δ := r/(‖J.toContinuousLinearMap‖+1)
  have hδ : 0 < δ := div_pos hr (by positivity)
  have hsmall : ‖J.toContinuousLinearMap‖*δ ≤ r := by
    calc
      _ ≤ (‖J.toContinuousLinearMap‖+1)*δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = r := by
        dsimp only [δ]
        field_simp [show ‖J.toContinuousLinearMap‖+1 ≠ 0 by positivity]
  let X := Metric.ball (0 : ℝ × SpaceModel) δ
  let F := fun b : ℝ × SpaceModel => z₀+L.symm (J b)
  have hImage (b : ℝ × SpaceModel) (hb : b ∈ X) : J b ∈ Metric.ball 0 r := by
    have hb' : ‖b‖ < δ := by simpa only [X,Metric.mem_ball,dist_zero_right] using hb
    rw [Metric.mem_ball,dist_zero_right]
    by_cases hz : ‖J.toContinuousLinearMap‖ = 0
    · exact lt_of_le_of_lt ((J.toContinuousLinearMap.le_opNorm b).trans_eq
        (by rw [hz,zero_mul])) hr
    · exact (lt_of_le_of_lt (J.toContinuousLinearMap.le_opNorm b)
        (mul_lt_mul_of_pos_left hb' (lt_of_le_of_ne (norm_nonneg _) (fun h => hz h.symm)))).trans_le hsmall
  have hMap : MapsTo F X e.target := fun b hb =>
    (hrect _ (hImage b hb) _ (Metric.mem_ball_self hr)).1
  have hVert (b : ℝ × SpaceModel) (hb : b ∈ X) :=
    (hrect _ (hImage b hb) _ (Metric.mem_ball_self hr)).2
  refine ⟨L,η,hη,δ,hδ,hMap,hVert,?_,?_,?_,?_,?_⟩
  · change e.symm (z₀+L.symm (J 0)) = p
    rw [map_zero,map_zero,add_zero]
    exact e.left_inv (mem_extChartAt_source p)
  · have hf : Continuous F := continuous_const.add (L.symm.continuous.comp J.continuous)
    exact (continuousOn_extChartAt_symm p).comp hf.continuousOn hMap
  · intro x hx y hy hxy
    change e.symm (F x) = e.symm (F y) at hxy
    have hh := congrArg e hxy
    rw [e.right_inv (hMap hx),e.right_inv (hMap hy)] at hh
    exact J.injective (L.symm.injective (add_left_cancel hh))
  · intro U hUX hU
    have hFopen : IsOpenMap F :=
      (Homeomorph.addLeft z₀).isOpenMap.comp (L.symm.isOpenMap.comp J.isOpenMap)
    have hUtarget : F '' U ⊆ e.target := by
      rintro _ ⟨x,hx,rfl⟩
      exact hMap (hUX hx)
    have he : e.symm '' (F '' U) = e.source ∩ e ⁻¹' (F '' U) := by
      ext q
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨e.map_target (hUtarget hz),by
          change e (e.symm z) ∈ F '' U
          rwa [e.right_inv (hUtarget hz)]⟩
      · rintro ⟨hq,hFq⟩
        exact ⟨e q,hFq,e.left_inv hq⟩
    have ho : IsOpen (e.source ∩ e ⁻¹' (F '' U)) :=
      (continuousOn_extChartAt p).isOpen_inter_preimage
        (isOpen_extChartAt_source p) (hFopen _ hU)
    rw [← he,image_image] at ho
    exact ho
  · intro x hx y hy ht hxy
    have hx' : ‖x‖ < δ := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    have hy' : ‖y‖ < δ := by simpa only [Metric.mem_ball,dist_zero_right] using hy
    exact nullFlux_box_cone g V p L z₀ J.toContinuousLinearMap hr hδ hsmall hrect hx' hy' ht hxy

end
end EMClassification

#print axioms EMClassification.nullFlux_actual_box_with_chart
