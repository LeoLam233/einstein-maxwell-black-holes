import TOD6_OTHER_END_ACTUAL_WRITTEN_STATIONARY_SWEEP_SPACELIKE_R4
import TOD6_OTHER_END_ACTUAL_NEAR_PLANE_UNIT_NORMAL_READ_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_PLANE_SMOOTH_WRITTEN_R2
import TOD2_ANY_END_KID_03_R3
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- The strict scalar margin in the original AF cut produces the
same physical positive swept derivative in the return point's chart. -/
theorem other_end_actual_native_ADM_margin_pays_positive_plane_sweep
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (p : H.outside) (x : SpaceModel) (hx : E.R₀ < ‖x‖) (he : E.ι x = p.val)
    (N : ℝ) (Y v dual : SpaceModel) (hv : v ≠ 0)
    (hSplit : H.T (E.ι x) = N • E.normal x + mfderiv CutModel STModel E.ι x Y)
    (hPos : ∀ w ≠ 0, 0 < H.g (E.ι x) (mfderiv CutModel STModel E.ι x w)
      (mfderiv CutModel STModel E.ι x w))
    (hDual : ∀ w : SpaceModel, H.g (E.ι x) (mfderiv CutModel STModel E.ι x dual)
      (mfderiv CutModel STModel E.ι x w) = inner ℝ v w)
    (hMargin : |N| * Real.sqrt (inner ℝ v dual) < inner ℝ Y v) :
    let P := innerSL ℝ v
    let Q := fun z : ℝ × P.ker => H.actualFlowboxWritten p
      (z.1, extChartAt STModel p.val (E.ι (x+z.2.val)))
    ∀ w ≠ 0, 0 < H.g p.val (fderiv ℝ Q (0,0) w) (fderiv ℝ Q (0,0) w) := by
  let P := innerSL ℝ v
  let J : SpaceModel →L[ℝ] SpaceTimeModel := mfderiv CutModel STModel E.ι x
  let B : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel →ₗ[ℝ] ℝ := {
    toFun := fun w => (H.g p.val w).toLinearMap
    map_add' := by
      intro u w
      apply LinearMap.ext
      intro t
      exact congrArg (fun A : SpaceTimeModel →L[ℝ] ℝ => A t) (map_add (H.g p.val) u w)
    map_smul' := by
      intro s u
      apply LinearMap.ext
      intro t
      exact congrArg (fun A : SpaceTimeModel →L[ℝ] ℝ => A t) (map_smul (H.g p.val) s u) }
  let G : SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ := (B.compl₁₂ J.toLinearMap) J.toLinearMap
  have hB : ∀ u w, B u w = B w u := actualMetric_symmetry H.g H.lorentz p.val
  have hG : ∀ u w, G u w = G w u := fun u w => hB (J u) (J w)
  have hPos' : ∀ w ≠ 0, 0 < G w w := by
    intro w hw
    change 0 < H.g p.val (J w) (J w)
    rw [←he]
    exact hPos w hw
  have hDual' (w : SpaceModel) : G dual w = inner ℝ v w := by
    change H.g p.val (J dual) (J w) = _
    rw [←he]
    exact hDual w
  obtain ⟨ν,hν,hL,hPlane⟩ := other_end_actual_fixed_plane_covector_gives_exact_unit_normal
    G hG hPos' v Y dual N hv hDual' hMargin
  have hT : H.actualFlowboxChartVelocity p = N • (show SpaceTimeModel from E.normal x) + J Y := by
    change chartForward p.val p.val (H.T p.val) = _
    rw [center_forward,←he]
    exact hSplit
  obtain ⟨hc,hc₀,hC⟩ := H.other_end_actual_native_marked_plane_smooth_written E x hx P
  simp only [he] at hc hc₀ hC
  have hRaw : MDifferentiableAt CutModel STModel E.ι x :=
    (E.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)).mdifferentiableAt (by simp)
  have hRead (w : P.ker) :
      fderiv ℝ (fun z : P.ker => extChartAt STModel p.val (E.ι (x+z.val))) 0 w = J w.val := by
    change fderiv ℝ (fun z : P.ker => ((extChartAt STModel p.val) ∘ E.ι) (x+z.val)) 0 w = J w.val
    rw [hC,←mfderiv_eq_fderiv]
    have hDiff := mdifferentiableAt_extChartAt (I:=STModel) (x:=p.val)
      (show E.ι x ∈ (chartAt SpaceTimeModel p.val).source by
        rw [he]; exact mem_chart_source SpaceTimeModel p.val)
    rw [mfderiv_comp x hDiff hRaw]
    change chartForward p.val (E.ι x) (J w.val) = _
    rw [he]
    exact center_forward p.val (show TVec p.val from J w.val)
  have hU := E.normal_actual x hx
  have hUnit : B (E.normal x) (E.normal x) = -1 := by
    change H.g p.val (E.normal x) (E.normal x) = -1
    rw [←he]
    exact hU.1
  have hOrth (w : SpaceModel) : B (E.normal x) (J w) = 0 := by
    change H.g p.val (E.normal x) (J w) = 0
    rw [←he]
    exact hU.2.2 w
  exact (H.other_end_actual_native_written_stationary_sweep_is_spacelike p P _ 0
    hc hc₀ B G hB hG hPos' J (E.normal x) N Y ν hUnit hOrth (fun _ _ => rfl)
    hT hν hL hPlane hRead).2.2

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_ADM_margin_pays_positive_plane_sweep
