import TOD6_OTHER_END_ACTUAL_HIT_GERM_OPEN_MEASURED_PIECE_R3
import TOD6_OTHER_END_ACTUAL_PROJECTED_LEVEL_COVERED_BY_LABELS_R4
import TOD6_OTHER_END_ACTUAL_LOCAL_CUT_TIME_ADMITTED_ON_SPHERE_R2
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
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside} {R : ℝ}
  {hR : H.R < R} {E : H.ActualSphereRay x₀ hR}
  {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}
attribute [local instance] actualPathCoverTopology

/-- Local area chart for the same global sphere-label hit map. The
implicit time is local, but acausality identifies it with the global
choice on every admitted original label in that physical chart. -/
theorem Shot.other_end_actual_global_hit_map_has_local_original_area_chart
    (h : E.Shot E.start s k f) (hs : H.GoodSphere R)
    (A : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (proj : SpaceModel →L[ℝ] LabelPlane)
    (T : Set M) (hSub : T ⊆ range H.cut.inclusion)
    (τ : LabelPlane → ℝ) (X : LabelPlane → SpaceModel) :
    let a := E.final
    let j := extChartAt LabelPlaneModel a
    let z := j a
    let D := H.otherEndActualHitSphereLabels x₀ hR E.time T
    let F := fun b => proj (otherEndActualOriginalEndCoordinate A (otherEndActualTargetHit
      (H:=H) (x₀:=x₀) (hR:=hR) (time:=E.time) T b))
    τ z = s → ContDiffAt ℝ (1+1) τ z → ContDiffAt ℝ (1+1) X z → A.R₀ < ‖X z‖ →
    (∀ᶠ b in 𝓝 z, H.sphereRayEndpoint R E.time (τ b,j.symm b) = A.ι (X b)) →
    (∀ᶠ y in 𝓝 z, H.admittedRay x₀ hR E.time (j.symm y) (τ y) →
      |(fderiv ℝ (proj ∘ X) y).det| ≤ 2 * H.raySphereDensity (R:=R) a E.time y) →
    ∃ U : Set ActualEndUnitSphere, IsOpen U ∧ a ∈ U ∧ U ⊆ j.source ∧
      (∀ b ∈ D ∩ U, F b = (proj ∘ X) (j b)) ∧
      (∀ y ∈ j '' (D ∩ U), HasFDerivAt (proj ∘ X) (fderiv ℝ (proj ∘ X) y) y ∧
        |(fderiv ℝ (proj ∘ X) y).det| ≤ 2 * H.raySphereDensity (R:=R) a E.time y) := by
  intro a j z D F hτ hτC hXC hRad hWrite hPrice
  let σ := fun b => τ (j b)
  have hSrc : a ∈ j.source := mem_extChartAt_source a
  have hO : IsOpen j.source := isOpen_extChartAt_source a
  have hjc : ContinuousAt j a := (continuousOn_extChartAt a).continuousAt (hO.mem_nhds hSrc)
  have hRad' : ∀ᶠ y in 𝓝 z, A.R₀ < ‖X y‖ := hXC.continuousAt.norm.eventually_mem (Ioi_mem_nhds hRad)
  have hEq : ∀ᶠ b in 𝓝 a, H.sphereRayEndpoint R E.time (σ b,b) = A.ι (X (j b)) := by
    filter_upwards [hO.eventually_mem hSrc,hjc.tendsto.eventually hWrite] with b hb hB
    change H.sphereRayEndpoint R E.time (τ (j b),j.symm (j b)) = _ at hB
    rwa [j.left_inv hb] at hB
  have hCut : ∀ᶠ b in 𝓝 a, H.sphereRayEndpoint R E.time (σ b,b) ∈ range H.cut.inclusion := by
    filter_upwards [hEq,hjc.tendsto.eventually hRad'] with b hb hr
    rw [hb]
    exact ⟨A.cutChart (X (j b)),(A.sameCut hr).symm⟩
  have hAdmits := h.other_end_local_cut_time_reads_actual_admitted_labels hs σ hτ
    ((hτC.continuousAt : ContinuousAt τ (j a)).comp (f:=fun b => j b) hjc) hCut T hSub
  have hDC := other_end_actual_C2_germ_has_eventually_differentiable_readback X z hXC
  apply other_end_actual_local_hit_germ_yields_open_measured_piece D F a (proj ∘ X)
    (H.raySphereDensity (R:=R) a E.time)
  filter_upwards [hEq,hO.eventually_mem hSrc,hAdmits,hjc.tendsto.eventually hRad',
    hjc.tendsto.eventually hPrice,hjc.tendsto.eventually hDC] with b hB hb ha hr hP hD
  intro hbD
  obtain ⟨hAdm,hT⟩ := ha.mp hbD
  refine ⟨?_,proj.differentiableAt.comp _ hD,?_⟩
  · change proj (otherEndActualOriginalEndCoordinate A (otherEndActualTargetHit
      (H:=H) (x₀:=x₀) (hR:=hR) (time:=E.time) T b)) = proj (X (j b))
    rw [other_end_same_label_target_hit_reads_the_admitted_parameter hs T hSub b (σ b) hAdm hT,
      hB,other_end_original_end_coordinate_reads_same_native_marking A _ hr]
  · apply hP
    rw [j.left_inv hb]
    exact hAdm

end ClassificationInput.ActualSphereRay
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.other_end_actual_global_hit_map_has_local_original_area_chart


