import C30RTod5OneActualTerminalAngularTensorAndBothGeneratedDriftsKeepEveryLiteralPhysicalFillingChartR3
import C30RSeatEndsTheSingleExtremeTerminalClockPacketCarriesTheSamePositiveSolenoidalDensityTheSameActualCorotationAndTheSameOriginalMetricAndFaradayJetsAsItsPhysicalZeroSectionR2

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds WedgeEdge ClassificationInput
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,E)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}

theorem c30rTod5_the_actual_extreme_cap_coordinates_read_its_own_normalized_gamma_metric_and_both_signed_physical_drifts
    {C:Type*}[TopologicalSpace C][ChartedSpace E C][IsManifold I₂ ∞ C]
    [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C]
    {j:ℝ→ℝ×C→M}
    (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
    (owned:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧
      originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
    (Γ:C→ℝ)(gs:ContMDiff I₂ RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
    (P:StationaryFlow C)(ps:ContMDiff (RModel.prod I₂) I₂ ∞ (fun w:ℝ×C=>P.eval w.1 w.2))
    (W:(x:C)→TangentSpace I₂ x)(Φ:C×ℝ→C)
    (fs:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)(zero:∀x,Φ (x,0)=x)
    (curve:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)
    (up:Bool):
    ∃ G:C30RTod5FixedNativePhysicalTerminalCapAngles C,
      G.Γ=Γ ∧ G.γ=actualOriginalChargedTangentGramCLM A ∧
      (∀y,G.Y y=orientedStationaryTime up 1 • mfderiv RModel I₂ (fun t=>P.eval t y) 0 (1:ℝ)) ∧
      (∀y,G.W y=orientedStationaryTime up 1 • W y):=by
  let γ:=actualOriginalChargedTangentGramCLM A
  obtain ⟨sym,pos,gr⟩:=each_true_full_angular_chart_of_the_genuine_charged_horizon_reads_the_same_smooth_positive_physical_tangent_Gram_on_its_entire_target A owned Γ gs gp pde
  have swap:ContMDiff (RModel.prod I₂) (ModelWithCorners.prod I₂ RModel) ∞ (fun w:ℝ×C=>(w.2,w.1)) :=
    contMDiff_snd.prodMk contMDiff_fst
  let G:=C30RTod5FixedNativePhysicalTerminalCapAngles.ofActualAngularActions Γ γ (fun y=>⟨gp y,sym y,pos y⟩)
    gs gr P.eval (fun t y=>Φ (y,t)) P.zero zero ps (fs.comp swap) (orientedStationaryTime up 1)
  refine ⟨G,rfl,rfl,fun _=>rfl,?_⟩
  intro y
  change orientedStationaryTime up 1 • mfderiv RModel I₂ (fun t=>Φ (y,t)) 0 (1:ℝ) = orientedStationaryTime up 1 • W y
  -- The second angular column is not a new vector field: it is the
  -- derivative at zero of the genuine integral curve of W.
  have dc:=DFunLike.congr_fun (curve y 0).mfderiv (1:ℝ)
  change mfderiv RModel I₂ (fun t=>Φ (y,t)) 0 (1:ℝ)=(1:ℝ) • W (Φ (y,0)) at dc
  rw [one_smul,zero y] at dc
  exact congrArg (fun v:E=>orientedStationaryTime up 1 • v) dc
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_extreme_cap_coordinates_read_its_own_normalized_gamma_metric_and_both_signed_physical_drifts
