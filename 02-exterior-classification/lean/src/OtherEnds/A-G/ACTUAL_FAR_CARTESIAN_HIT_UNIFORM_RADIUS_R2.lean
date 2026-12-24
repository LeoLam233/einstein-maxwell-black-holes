import TOD6_OTHER_END_ACTUAL_RAY_SAME_TUBE_CARTESIAN_HIT_R2
import TOD6_OTHER_END_ACTUAL_FAR_END_SAME_CUT_TUBE_R9
import NULL_AREA_ACTUAL_LABEL_BEAM_COLUMNS_R5
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput.ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x₀ hR}
  {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}
attribute [local instance] actualPathCoverTopology

theorem other_end_actual_original_far_end_hit_in_cartesian_coordinates_uniform
    (A : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) :
    ∃ R₁ ≥ max A.R₀ 1,
      ∀ {x₀ : H.outside} {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x₀ hR}
        {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M},
        E.Shot E.start s k f → H.GoodSphere R →
        ∀ (x : SpaceModel), R₁ < ‖x‖ →
      A.ι x = H.coverPoint x₀ E.start →
      ∀ (a : ActualEndUnitSphere) (z : LabelPlane),
        z ∈ (extChartAt LabelPlaneModel a).target →
        (extChartAt LabelPlaneModel a).symm z = E.final →
        ∃ (p : M) (P : ℝ × LabelPlane → SpaceTimeModel) (τ : LabelPlane → ℝ)
          (X : LabelPlane → SpaceModel),
          τ z = s ∧ X z = x ∧ ContDiffAt ℝ (1+1) τ z ∧
          ContDiffAt ℝ (1+1) X z ∧ ContDiffAt ℝ (1+1) P (s,z) ∧
          (∀ᶠ b in 𝓝 (s,z), P b ∈ (extChartAt STModel p).target ∧
            H.sphereRayEndpoint R E.time (b.1,(extChartAt LabelPlaneModel a).symm b.2) =
              (extChartAt STModel p).symm (P b)) ∧
          (∀ᶠ b in 𝓝 z, P (τ b,b) = extChartAt STModel p (A.ι (X b))) ∧
          (∀ᶠ b in 𝓝 z, H.sphereRayEndpoint R E.time (τ b,(extChartAt LabelPlaneModel a).symm b) =
            A.ι (X b)) ∧
          let V := fun i => fderiv ℝ P (s,z)
            (rayParameterFrame.symm ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
          let QMetric := chartB (coordTensor H.g p) (P (s,z))
          V 0 = -chartForward p (H.coverPoint x₀ E.start) k ∧
            QMetric (V 0) (V 0) = 0 ∧ (∀ i : Fin 2, QMetric (V 0) (V i.succ) = 0) ∧
            canonicalPositionGram H R E.time s E.final
              (fderiv ℝ (writtenSphereLabel a) z (labelAxis 0))
              (fderiv ℝ (writtenSphereLabel a) z (labelAxis 1)) =
            rayGramDet (QMetric (V 1) (V 1)) (QMetric (V 1) (V 2)) (QMetric (V 2) (V 2)) := by
  obtain ⟨R₁,hR₁,hTube⟩ := H.other_end_actual_far_end_has_same_null_transverse_tube A
  refine ⟨R₁,hR₁,?_⟩
  intro x₀ R hR E s k f h hs x hx hxAt a z hz ha
  obtain ⟨p,P,hP,hEq,hColumns⟩ := h.actualLabelBeam_columns hs a z hz ha
  let j := (extChartAt STModel p) ∘ A.ι
  let Kvel := -chartForward p (H.coverPoint x₀ E.start) k
  have hCenter := hEq.self_of_nhds
  have hFlight := h.flight
  rw [←E.end_state] at hFlight
  have hStart : H.sphereRayEndpoint R E.time (s,E.final) = H.coverPoint x₀ E.start :=
    congrArg Prod.fst (pastPhase_eq (a:=(s,H.sphereState E.time R E.final)) hFlight)
  have hInv : (extChartAt STModel p).symm (P (s,z)) = A.ι x := by
    rw [←hCenter.2,ha,hStart,hxAt]
  have hSrc : A.ι x ∈ (extChartAt STModel p).source :=
    hInv ▸ (extChartAt STModel p).map_target hCenter.1
  have hAt : P (s,z) = j x := by
    change P (s,z) = extChartAt STModel p (A.ι x)
    rw [←hInv,(extChartAt STModel p).right_inv hCenter.1]
  have hAxis := hColumns.1
  dsimp only at hAxis
  rw [rayParameterFrame_time_axis] at hAxis
  have hNull := hColumns.2.1
  dsimp only at hNull
  rw [rayParameterFrame_time_axis,hAxis,hAt] at hNull
  have hNe : Kvel ≠ 0 := by
    intro hZero
    have hp' : H.coverPoint x₀ E.start ∈ (extChartAt STModel p).source := hxAt ▸ hSrc
    have hZero' : chartForward p (H.coverPoint x₀ E.start) k = 0 := by
      simpa [Kvel] using hZero
    apply h.tangent_nonzero
    rw [←chartBackward_forward p (H.coverPoint x₀ E.start) hp' k,hZero',map_zero]
    rfl
  obtain ⟨K,hKpt,hK,hSmooth⟩ := hTube x hx p hSrc Kvel hNe hNull
  obtain ⟨τ,X,hτ,hX,hτC,hXC,hWrite⟩ := other_end_actual_ray_hit_decoded_in_its_same_cut_tube
    j Kvel K hK P s z x hKpt hAt hP (hSmooth.of_le (by simp)) hAxis
  have hNear : Tendsto (fun y : LabelPlane => (τ y,y)) (𝓝 z) (𝓝 (s,z)) := by
    rw [←hτ]
    exact hτC.continuousAt.prodMk continuousAt_id
  have hR : A.R₀ < ‖x‖ := (le_max_left _ _).trans_lt (hR₁.trans_lt hx)
  have hA : ContinuousAt A.ι x :=
    A.smooth.continuousOn.continuousAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hR)
  have hAX : ContinuousAt (A.ι ∘ X) z := by
    exact ((hX.symm ▸ hA) : ContinuousAt A.ι (X z)).comp hXC.continuousAt
  have hNearA : ∀ᶠ y in 𝓝 z, A.ι (X y) ∈ (extChartAt STModel p).source := by
    have hSrc' : (A.ι ∘ X) z ∈ (extChartAt STModel p).source := by simpa [hX] using hSrc
    exact hAX.eventually_mem ((isOpen_extChartAt_source p).mem_nhds hSrc')
  refine ⟨p,P,τ,X,hτ,hX,hτC,hXC,hP,hEq,hWrite,?_,hColumns⟩
  filter_upwards [hNear.eventually hEq,hWrite,hNearA] with b hb hw hAb
  rw [hb.2,hw]
  change (extChartAt STModel p).symm (extChartAt STModel p (A.ι (X b))) = _
  exact (extChartAt STModel p).left_inv hAb

end ClassificationInput.ActualSphereRay
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.other_end_actual_original_far_end_hit_in_cartesian_coordinates_uniform

