import TOD6_ACTUAL_HORIZON_RETURN_GAMMA_R7
import TOD6_HORIZON_ACTUAL_RETURN_GAMMA_ESCAPE_R2
import TOD6_ACTUAL_RETURN_DERIVATIVE_NORM_ESCAPE_R8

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
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The genuine recurrent horizon returns come with moving physical
Lorentz frames and a genuinely escaping boost angle. Every frame
and isometry is constructed from the original spacetime. -/
theorem actual_horizon_recurrence_boost_angle
    {p : M} (hpH : p ∈ H.HplusClosed)
    (hpI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop)
    (hr : Tendsto (fun n => H.flow.eval (τ n) p) atTop (𝓝 p)) :
    let e := extChartAt STModel p
    let G := chartB (coordTensor H.g p)
    let z := e p
    let w := fun n => e (H.flow.eval (τ n) p)
    ∃ q : Fin 4 → SpaceTimeModel → SpaceTimeModel,
      ∃ L : ℕ → SpaceTimeModel ≃L[ℝ] SpaceTimeModel,
        (∀ i, ContinuousAt (q i) z) ∧
        (∀ᶠ y in 𝓝 z, ∀ i j, G y (q i y) (q j y) =
          if i=j then horizonLorentzFrameSign i else 0) ∧
        (∀ᶠ n in atTop,
          (L n).toContinuousLinearMap = fderiv ℝ (H.stationWrite (τ n) p p) z ∧
            ∀ a b, G (w n) (L n a) (L n b) = G z a b) ∧
        Tendsto (fun n => -G (w n) (q 0 (w n)) (L n (q 0 z))) atTop atTop := by
  let e := extChartAt STModel p
  let z := e p
  let G := chartB (coordTensor H.g p)
  let w := fun n => e (H.flow.eval (τ n) p)
  obtain ⟨q,hQc,hQ,hQT⟩ := H.actual_horizon_moving_lorentz_frame p
  obtain ⟨L,hIso⟩ := H.actual_horizon_return_chart_isometries p τ hr
  have hPos := H.actual_horizon_return_gamma_ge_one p τ hr q hQ hQT L hIso
  have hDer := H.actual_horizon_return_derivative_norm_escape hpH hpI hτ hr
  have hNorm : Tendsto (fun n => ‖(L n).toContinuousLinearMap‖) atTop atTop :=
    hDer.congr' (hIso.mono fun _ h => congrArg norm h.1.symm)
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hW : Tendsto w atTop (𝓝 z) :=
    ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hp)).tendsto.comp hr
  have hQlim (i : Fin 4) : Tendsto (fun n => q i (w n)) atTop (𝓝 (q i z)) :=
    (hQc i).tendsto.comp hW
  have hM : ∀ᶠ n in atTop, (∀ a b, G (w n) a b = G (w n) b a) ∧
      (∀ a b, G (w n) (L n a) (L n b) = G z a b) ∧
      ∀ i j, G (w n) (q i (w n)) (q j (w n)) =
        if i=j then horizonLorentzFrameSign i else 0 := by
    filter_upwards [hIso,hW.eventually hQ] with n hI hFrame
    exact ⟨chartB_symm H.g H.lorentz p (w n),hI.2,hFrame⟩
  exact ⟨q,L,hQc,hQ,hIso,horizon_actual_return_gamma_escape finrank_euclideanSpace_fin
    (G z) (fun i => q i z) hQ.self_of_nhds (G ∘ w)
    (fun n i => q i (w n)) (fun i => q i z) hQlim L hNorm hM hPos⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_recurrence_boost_angle

