import TOD6_ACTUAL_EXP_UPPER_SUPPORT_OUTSIDE_R2
import TOD6_ACTUAL_BOOST_STATES_LIMIT
import TOD6_ACTUAL_HORIZON_BOOST_PARAMETER_PHASE

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
open GeodesicPath
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Exclusion of every fixed parameter of the original limiting
exponential support from the true exterior. The inverse boost,
not merely an arbitrary pair of limiting curves, supplies the
phase correspondence. -/
theorem actual_horizon_boost_limit_not_outside
    (xFar : SpaceModel) (hFar : H.R < ‖xFar‖) (p : M)
    {O : Set SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O (extChartAt STModel p p))
    (hO : O ⊆ (extChartAt STModel p).target)
    (hAbove : ∀ y ∈ O, (extChartAt STModel p).symm y ∈
      chronoFuture H.g H.timeDirection H.saturatedEnd)
    {τ lam : ℕ → ℝ} (hτ : Tendsto τ atTop atTop) (hLam : Tendsto lam atTop atTop)
    (hr : Tendsto (fun n => H.flow.eval (τ n) p) atTop (𝓝 p))
    (L : ℕ → SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hL : ∀ᶠ n in atTop, (L n).toContinuousLinearMap =
      fderiv ℝ (H.stationWrite (τ n) p p) (extChartAt STModel p p))
    {K U V K' U' V' : ℕ → SpaceTimeModel}
    {K₀ U₀ V₀ K'₀ U'₀ V'₀ : SpaceTimeModel}
    (hK : Tendsto K atTop (𝓝 K₀)) (hU : Tendsto U atTop (𝓝 U₀))
    (hV : Tendsto V atTop (𝓝 V₀)) (hK' : Tendsto K' atTop (𝓝 K'₀))
    (hU' : Tendsto U' atTop (𝓝 U'₀)) (hV' : Tendsto V' atTop (𝓝 V'₀))
    (k a b : ℝ)
    (hInv : ∀ᶠ n in atTop, (L n).symm (k • K' n+a • U' n+b • V' n) =
      ((lam n)⁻¹*k) • K n+a • U n+b • V n) :
    let e := extChartAt STModel p
    let z := e p
    let w := fun n => e (H.flow.eval (τ n) p)
    let u₀ := ((z,a • U₀+b • V₀) : GeodesicState)
    let v₀ := ((z,k • K'₀+a • U'₀+b • V'₀) : GeodesicState)
    let uN := fun n => ((z,((lam n)⁻¹*k) • K n+a • U n+b • V n) : GeodesicState)
    let vN := fun n => ((w n,k • K' n+a • U' n+b • V' n) : GeodesicState)
    u₀ ∈ A.domain → v₀ ∈ A.domain →
    (∀ᶠ n in atTop, uN n ∈ A.domain ∧ vN n ∈ A.domain) →
    e.symm (A.exp v₀) ∉ H.outside := by
  dsimp only
  intro hu hv hDom
  let e := extChartAt STModel p
  let z := e p
  let w := fun n => e (H.flow.eval (τ n) p)
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hW : Tendsto w atTop (𝓝 z) :=
    ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hp)).tendsto.comp hr
  obtain ⟨hUL,hVL⟩ := horizon_boost_actual_state_limits (z:=z) hW lam hLam K₀ K'₀ U₀ V₀ U'₀ V'₀
    hK hK' hU hV hU' hV' k a b
  apply H.actual_exp_upper_support_outside xFar hFar p p A A hO hO hAbove hτ hu hv hUL hVL
  filter_upwards [hDom,hL,hInv,hr.eventually ((isOpen_extChartAt_source p).mem_nhds hp)]
    with n hn hLn hInvn hChart
  exact ⟨hn.1,hn.2,H.actual_horizon_boost_parameter_phase p (τ n) hChart (L n) hLn _ _ hInvn⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_boost_limit_not_outside

