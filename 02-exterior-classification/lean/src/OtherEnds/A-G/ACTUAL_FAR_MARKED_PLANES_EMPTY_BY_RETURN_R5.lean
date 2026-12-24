import TOD6_OTHER_END_ACTUAL_NATIVE_PLANE_RETURN_NO_MINIMUM_R5
import TOD6_OTHER_END_ACTUAL_FAR_PLANE_RETURN_MINIMUM_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

/-- Far marked planes with uniformly spacelike physical sweeps cannot
meet the given component of the original exterior cut. -/
theorem other_end_actual_far_marked_planes_are_empty_by_return_minimum
    (H : ClassificationInput (M:=M) (S:=S)) (o : H.outside)
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (hx₀ : x₀ ∈ H.cutInExterior)
    (x : SpaceModel) (hx : H.R < ‖x‖) {r : ℝ} (hr : H.R < r)
    (B : Set H.outside) (hB : IsCompact B) (hne : B.Nonempty)
    (hTail : ∀ z ∈ B, z.val ∈ endTail H.selectedEnd.ι H.R)
    (hCut : B ⊆ H.cutInExterior)
    (hSphere : B = range (H.actualSphereChart hr)) (hGood : H.GoodSphere r)
    (hTube : IsClosed (H.closedTube r))
    (P : SpaceModel →L[ℝ] ℝ) (hP : P ≠ 0) (d R₀ : ℝ)
    (hBound : ∀ y : SpaceModel, E.R₀ < ‖y‖ →
      (∃ q ∈ B, q.val = E.ι y) → |P y| ≤ d)
    (hFar : ∀ (p : H.outside) (u : SpaceModel), E.R₀ < ‖u‖ → R₀ < ‖u‖ → E.ι u = p.val →
      p ∈ H.cutComponent x₀ → p.val ∈ chronoFuture H.g H.timeDirection H.saturatedEnd ∧
      p ∉ H.closedTube r ∧
      let Q := fun z : ℝ × P.ker => H.actualFlowboxWritten p
        (z.1, extChartAt STModel p.val (E.ι (u+z.2.val)))
      ∀ w ≠ 0, 0 < H.g p.val (fderiv ℝ Q (0,0) w) (fderiv ℝ Q (0,0) w)) :
    ∃ C : ℝ, ∀ (p : H.outside) (u : SpaceModel), p ∈ H.cutComponent x₀ →
      E.R₀ < ‖u‖ → E.ι u = p.val → |P u| ≤ C := by
  obtain ⟨R,hR,hAtt⟩ := H.other_end_actual_far_plane_return_time_attains_same_minimum
    E x₀ hx₀ x hx B hB hne hTail hCut P d hBound
  refine ⟨max (max (‖P‖ * R) d) (‖P‖ * R₀),?_⟩
  intro p u hp hu he
  by_contra! hc
  let K := {p' : H.outside | p' ∈ H.cutComponent x₀ ∧
    ∃ y : SpaceModel, E.R₀ < ‖y‖ ∧ E.ι y = p'.val ∧ P y = P u}
  obtain ⟨q,⟨hq,v,hv,hve,hPu⟩,hMin⟩ := hAtt (P u) ((le_max_left _ _).trans_lt hc)
    (show K.Nonempty from ⟨p,hp,u,hu,he,rfl⟩)
  have hvR : R₀ < ‖v‖ := by
    by_contra! hh
    have hOp := P.le_opNorm v
    rw [Real.norm_eq_abs,hPu] at hOp
    exact (not_lt_of_ge (hOp.trans (mul_le_mul_of_nonneg_left hh (norm_nonneg P))))
      ((le_max_right _ _).trans_lt hc)
  obtain ⟨hFuture,hExt,hPos⟩ := hFar q v hv hvR hve hq
  exact other_end_actual_spacelike_native_plane_no_return_minimum o E x₀ q hq v hv hve P hP
    x hx hr B hB hne hTail hSphere hGood hTube hFuture hExt
    (by simpa only [hPu] using hMin) hPos

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_far_marked_planes_are_empty_by_return_minimum
