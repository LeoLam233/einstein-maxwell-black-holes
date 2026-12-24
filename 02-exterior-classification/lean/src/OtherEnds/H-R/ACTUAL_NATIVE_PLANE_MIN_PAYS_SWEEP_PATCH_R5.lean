import TOD6_OTHER_END_ACTUAL_NATIVE_SWEEP_SAME_COMPONENT_REGISTRATION_R3
import TOD6_OTHER_END_ACTUAL_SWEEP_PARAMETER_FINRANK_R2
import TOD6_OTHER_END_ACTUAL_RETURN_MIN_LOCAL_WRITTEN_PAYS_PATCH_R5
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
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside}

set_option maxHeartbeats 900000 in
/-- Under the physical swept-plane positivity, the entire certificate at
the return minimum stays in the same marked component of the actual cut. -/
theorem other_end_actual_native_plane_min_produces_marked_patch
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ p : H.outside) (hp : p ∈ H.cutComponent x₀)
    (u : SpaceModel) (hu : E.R₀ < ‖u‖) (he : E.ι u = p.val)
    (P : SpaceModel →L[ℝ] ℝ) (hP : P ≠ 0)
    (x : SpaceModel) (hx : H.R < ‖x‖) (B₀ : Set H.outside)
    (hB₀ : IsCompact B₀) (hne : B₀.Nonempty) (hTail : ∀ q ∈ B₀, q.val ∈ endTail H.selectedEnd.ι H.R)
    (hMin : ∀ q ∈ {d : H.outside | d ∈ H.cutComponent x₀ ∧
      ∃ y : SpaceModel, E.R₀ < ‖y‖ ∧ E.ι y = d.val ∧ P y = P u},
        H.otherEndActualForwardArrival B₀ p + H.otherEndActualBackwardArrival B₀ p ≤
        H.otherEndActualForwardArrival B₀ q + H.otherEndActualBackwardArrival B₀ q)
    (hPos :
      let Q := fun z : ℝ × P.ker => H.actualFlowboxWritten p
        (z.1, extChartAt STModel p.val (E.ι (u+z.2.val)))
      ∀ w ≠ 0, 0 < H.g p.val (fderiv ℝ Q (0,0) w) (fderiv ℝ Q (0,0) w))
    {a q b : actualPathClassCover o} (hq : H.coverPoint o q = p.val)
    (L : H.NormalLeg o a q) (R : H.NormalLeg o q b) (hl : L.world = 0) (hr : R.world = 0)
    (A₀ A₁ : H.outside) (hA₀ : A₀ ∈ B₀) (hA₁ : A₁ ∈ B₀)
    (h0 : CausalReach H.g H.timeDirection
      (H.flow.eval (-(H.otherEndActualBackwardArrival B₀ p)) A₀.val) (H.coverPoint o a))
    (h1 : CausalReach H.g H.timeDirection (H.coverPoint o b)
      (H.flow.eval (H.otherEndActualForwardArrival B₀ p) A₁.val)) :
    ∃ (U : Set (actualPathClassCover o)) (s : ℝ),
      0 < s ∧ R.k0 = s • L.k1 ∧ Nonempty (OtherEndMarkedPatchGeometry L R U) ∧
      ∀ z ∈ U, ∃ d ∈ {d : H.outside | d ∈ H.cutComponent x₀ ∧
        ∃ y : SpaceModel, E.R₀ < ‖y‖ ∧ E.ι y = d.val ∧ P y = P u},
        ∃ t : ℝ, H.coverPoint o z = H.flow.eval t d.val := by
  let c := fun v : P.ker => extChartAt STModel p.val (E.ι (u+v.val))
  let Q := fun z : ℝ × P.ker => H.actualFlowboxWritten p (z.1,c z.2)
  obtain ⟨hc,hc₀,_⟩ := H.other_end_actual_native_marked_plane_smooth_written E u hu P
  simp only [he] at hc hc₀
  obtain ⟨hSmooth,_⟩ := H.other_end_actual_written_swept_plane_jet p c 0 hc hc₀
  have hQ₀ : Q (0,0) = extChartAt STModel p.val p.val := by
    change H.actualFlowboxWritten p (0,c 0) = _
    rw [show c 0 = extChartAt STModel p.val p.val from hc₀]
    rw [ClassificationInput.actualFlowboxWritten,H.flow.zero,(extChartAt STModel p.val).left_inv (mem_extChartAt_source p.val)]
  have hReg := H.other_end_actual_native_plane_sweep_reads_same_cut_component E x₀ p hp u hu he P
  have hReg' : ∀ᶠ z in 𝓝 ((0:ℝ),(0:P.ker)),
      ∃ d ∈ {d : H.outside | d ∈ H.cutComponent x₀ ∧
        ∃ y : SpaceModel, E.R₀ < ‖y‖ ∧ E.ι y = d.val ∧ P y = P u},
        ∃ t : ℝ, (extChartAt STModel (H.coverPoint o q)).symm (Q z) = H.flow.eval t d.val := by
    filter_upwards [hReg] with z ⟨d,hd,hd',hz⟩
    exact ⟨d,⟨hd,hd'⟩,z.1,by rw [hq]; exact hz⟩
  exact other_end_actual_return_minimum_local_written_sweep_pays_aligned_patch x hx B₀ hB₀ hne hTail
    _ p hMin L R hl hr A₀ A₁ hA₀ hA₁ h0 h1 Q (0,0) hSmooth
    (other_end_actual_sweep_parameter_finrank P hP)
    (by rw [hq]; exact hQ₀) (by rw [hq]; exact hPos) hReg'

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_plane_min_produces_marked_patch
