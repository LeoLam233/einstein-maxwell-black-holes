import C30RTod5OneCompactOriginalModelPaysTheSameLiteralPhysicalSwitchToleranceBeforeAnyLaterFillingIsChosen
import C30RTod5TheSameInstalledPhysicalCapKeepsItsExactNormalizedMatrixWhenTheTrueSignedTravelRadialLegReversesR3
import C30RTod5TheActualChargedCylindricalNormalModelPaysItsWholePositiveScreenAndExactTemporalDualInTheSameTravelFrame

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap Metric
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M U J I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ U][Fintype I]
  {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}

/-- The installed cap does not have to be compared with a different
model. Its own positive charged cylindrical screen gives exactly the fixed normal
matrix in the true reflected travel frame. The smallness threshold
for the physical raw Gram is uniform in all later cut choices. -/
theorem c30rTod5_the_literal_fixed_extreme_cap_pays_the_timelike_interpolation_on_both_original_signed_copies
    {Y:Type*}[TopologicalSpace Y](B:Set Y)(BC:IsCompact B)
    (Γ:Y→ℝ)(γ:Y→Ω→L[ℝ]Ω→L[ℝ]ℝ)
    (sym:∀ y∈B,∀u v,γ y u v=γ y v u)
    (Ns:ContinuousOn (fun y=>c30rTod5NormalizedOriginalExtremeCapFourMatrix (Γ y) (γ y)) B)
    (inverse:∀y∈B,let N:=c30rTod5NormalizedOriginalExtremeCapFourMatrix (Γ y) (γ y);N.det<0∧(N⁻¹) 0 0<0):
    ∃δ>0,∀ {K:Set (C30RBase H)}{d:K→ℝ}
      {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) J Ω}
      {L:(ℝ×Ω)≃L[ℝ]SpaceModel} {R:C30RTod5ActualSameTruncationShellRoster A L I} {S₀:Set ℝ}
      (D:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster D Qe A L R S₀)
      (P:C30RTod5OriginalAngularCapSeed R S₀),
      (∀ j,W.model j=P.producesIntrinsicCaps.writtenModel j)→
      ∀ (old:Bool×C30RBase H)(terminal:J)(j:J)(p:Bool×C30RBase H)(x:ActualFillingDouble d)(q:Y),
      let C:=A.closedWrittenDoubleCover.repackNative L
      let source:=(W.physicalRoomBook old terminal).physicalFilling
      let y:=(C.chart (.inr j)) x
      let Z:=W.actualWholePhysicalFill old terminal
      let i:=R.label j
      let key:=((1:ℝ),(L.symm y).2)
      let r:=c30rTod5ActualRoundedRadiusOfExistingCap P j y
      x∈source.room (.switch j p)→q∈B→0<r→
      P.kind i=.degenerate → P.Γ j key=Γ q → P.γ j key=γ q →
      ∀ sign:ℝ,sign^2=1→
      let F:=P.producesIntrinsicCaps
      let a:=match P.kind i with
        | .asymptoticallyFlat=>(P.timeUnits i)⁻¹
        | _=>(P.timeUnits i*r)⁻¹
      let b:=match P.kind i with
        | .degenerate=>P.gapUnits i*r
        | _=>P.gapUnits i
      let c:=match P.kind i with
        | .asymptoticallyFlat=>r⁻¹
        | _=>(1:ℝ)
      (∀ (ha:a≠0)(hb:sign*b≠0)(hc:c≠0),
        let E₀:=c30rTod5PhysicalCapTravelFrame L a (sign*b) c ha hb hc (F.drift j (1,y))
        let C₀:=actualChartJacobian E₀ (0:SpaceTimeModel)
        dist (C₀.transpose*source.G (.switch j p) 1 y*C₀) (c30rTod5NormalizedOriginalExtremeCapFourMatrix (Γ q) (γ q))<δ)→
      let u:=actualAxisRepack.symm ((1:ℝ),L (0,-F.drift j (1,y)))
      actualFillingPair4 (Z.actualTensor 1 (.inr j) y) u u<0:=by
  let N:=fun y=>c30rTod5NormalizedOriginalExtremeCapFourMatrix (Γ y) (γ y)
  obtain ⟨δ,dp,paid⟩:=
    c30rTod5_the_original_fixed_model_selects_one_uniform_switch_time_direction_tolerance_before_all_later_physical_cuts
      (H:=H) (τ:=τ) (I:=I) (J:=J) B BC N Ns inverse
  refine ⟨δ,dp,?_⟩
  intro K d A L R S₀ D Qe W P installed old terminal j p x q C source y Z i key r xs qb rp kind Γread γread sign sign₂ F a b c near u
  have xC:x∈(C.chart (.inr j)).source:=source.atHome (.switch j p) xs
  have yC:y∈(C.chart (.inr j)).target:=(C.chart (.inr j)).map_source xC
  obtain ⟨ha,hb,hc,fit⟩:=
    c30rTod5_the_exact_same_true_cap_has_one_normalized_matrix_on_either_signed_radial_copy P j W.one y yC rp sign sign₂
  let E₀:=c30rTod5PhysicalCapTravelFrame L a (sign*b) c ha hb hc (F.drift j (1,y))
  let C₀:=actualChartJacobian E₀ (0:SpaceTimeModel)
  have limit:C₀.transpose*F.writtenModel j 1 y*C₀=N q:=by
    refine fit.trans ?_
    have k:P.kind (R.label j)=.degenerate:=kind
    have A₀:P.Γ j (1,(L.symm y).2)=Γ q:=Γread
    have A₁:P.γ j (1,(L.symm y).2)=γ q:=γread
    simp only [k,A₀,A₁,one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N,c30rTod5NormalizedOriginalExtremeCapFourMatrix,sym q qb]
  exact paid D Qe W F installed old terminal q qb j p x xs a (sign*b) c ha hb hc limit (near ha hb hc)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_literal_fixed_extreme_cap_pays_the_timelike_interpolation_on_both_original_signed_copies

