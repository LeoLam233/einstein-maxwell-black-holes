import TOD6_OTHER_END_ACTUAL_AT_EVERY_ACTUAL_ORDINARY_HORIZON_EVENT_THE_SAME_NATIVE_NULL_FOLIATION_ROOM_HAS_BOTH_PHYSICAL_CHART_INVERSES_AND_READS_ITS_OWN_TWO_ANGULAR_LABELS_ON_ALL_REAL_NULL_ARCS_R4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem OriginalActualOrdinaryNullLeafRoom.the_actual_ambient_stationary_foliation_chart_change_carries_the_genuine_zero_face_exactly_and_its_derivative_is_the_original_stationary_pushforward_with_the_two_native_chart_derivatives
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (A:OriginalActualOrdinaryNullLeafRoom H p)
    (s:ℝ) (B:OriginalActualOrdinaryNullLeafRoom H (H.flow.eval s p)):
    let Z:=B.read ∘ H.flow.eval s ∘ A.toPhysical
    Z 0=0 ∧ DifferentiableAt ℝ Z 0 ∧ (∀ᶠ n in 𝓝 (0:OriginalGeneratorTubeParameters),(Z n).2.2=0 ↔ n.2.2=0) ∧
      ∀u:OriginalGeneratorTubeParameters,fderiv ℝ Z 0 u=
        mfderiv STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) B.read (H.flow.eval s p)
          (mfderiv STModel STModel (H.flow.eval s) p (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel A.toPhysical 0 u)):=by
  let I:=𝓘(ℝ,OriginalGeneratorTubeParameters)
  let Y:=H.flow.eval s ∘ A.toPhysical
  let Z:=B.read ∘ Y
  have y0:Y 0=H.flow.eval s p:=by change H.flow.eval s (A.toPhysical 0)=_;rw [A.to_zero]
  have z0:Z 0=0:=by change B.read (Y 0)=0;rw [y0,B.read_center]
  have dA:MDifferentiableAt I STModel A.toPhysical 0:=A.to_regular.mdifferentiableAt (by decide)
  have dS:MDifferentiableAt STModel STModel (H.flow.eval s) p:=(H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)
  have dB:MDifferentiableAt STModel I B.read (H.flow.eval s p):=B.read_regular.mdifferentiableAt (by decide)
  have dS0:MDifferentiableAt STModel STModel (H.flow.eval s) (A.toPhysical 0):=by rw [A.to_zero];exact dS
  have dY:MDifferentiableAt I STModel Y 0:=dS0.comp 0 dA
  have dB0:MDifferentiableAt STModel I B.read (Y 0):=by rw [y0];exact dB
  have dZ:MDifferentiableAt I I Z 0:=dB0.comp 0 dY
  have zc:Tendsto Z (𝓝 0) (𝓝 0):=by simpa only [z0] using dZ.continuousAt.tendsto
  have yc:Tendsto Y (𝓝 0) (𝓝 (H.flow.eval s p)):=by simpa only [y0] using dY.continuousAt.tendsto
  refine ⟨z0,mdifferentiableAt_iff_differentiableAt.mp dZ,?_,?_⟩
  · filter_upwards [A.native_face,zc.eventually B.native_face,yc.eventually B.event_inverse] with n hn hz hInv
    have eq:B.toPhysical (Z n)=Y n:=hInv
    constructor
    · intro v
      have inside:=hz.2.1.mpr v
      rw [eq] at inside
      have back:=H.actual_Hplus_closed_stationary (-s) inside
      change H.flow.eval (-s) (H.flow.eval s (A.toPhysical n))∈H.HplusClosed at back
      rw [←H.flow.add,neg_add_cancel,H.flow.zero] at back
      exact hn.2.1.mp back
    · intro h
      apply hz.2.1.mp
      rw [eq]
      exact H.actual_Hplus_closed_stationary s (hn.2.1.mpr h)
  · intro u
    have b:=mfderiv_comp_apply_of_eq (0:OriginalGeneratorTubeParameters) dB dY y0 u
    have c:=mfderiv_comp_apply_of_eq (0:OriginalGeneratorTubeParameters) dS dA A.to_zero u
    change mfderiv I I Z 0 u=_ at b
    rw [mfderiv_eq_fderiv] at b
    exact b.trans (congrArg (fun t:TVec (H.flow.eval s p)=>mfderiv STModel I B.read (H.flow.eval s p) t) c)
end
end EMClassification
#print axioms EMClassification.OriginalActualOrdinaryNullLeafRoom.the_actual_ambient_stationary_foliation_chart_change_carries_the_genuine_zero_face_exactly_and_its_derivative_is_the_original_stationary_pushforward_with_the_two_native_chart_derivatives
