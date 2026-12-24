import C30RTod6TheSameInstalledTrueTerminalCapOfTheParameterDependentSolvedDoublePaysBothAngularPowerConditionsFromItsOneMeasuredOriginalMotionAndActualTrace
namespace EMClassification.Tod4
open Set
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
variable {M U E : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : ClassificationInput (M:=M) (S:=U)}
variable {K : Set (C30RBase H)} {d : K → ℝ} {T N : Type*} [Fintype N]
variable {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
variable {L : (ℝ×E)≃L[ℝ]SpaceModel}
variable {R : C30RTod5ActualSameTruncationShellRoster A L N} {band : Set ℝ}

/-- The old slice of the actual parameterized installation. Even its total
coordinate representatives, not only the restrictions to their domains, are identical. -/
def c30rTod6TheSameInstalledAngularBookRestrictedToAnActualSubband
    (P : C30RTod5OriginalAngularCapSeed R band) (small : Set ℝ) (sub : small ⊆ band) :
    C30RTod5OriginalAngularCapSeed R small where
  kind := P.kind
  scale := P.scale
  gapUnits := P.gapUnits
  timeUnits := P.timeUnits
  κ := P.κ
  scalePos := P.scalePos
  gapUnitsPos := P.gapUnitsPos
  timeUnitsPos := P.timeUnitsPos
  κPos := P.κPos
  paramPos := fun s h=>P.paramPos s (sub h)
  Γ := P.Γ
  γ := P.γ
  Y := P.Y
  W := P.W
  smooth j := by
    have mono : small ×ˢ (Prod.snd '' (A.terminal j).target) ⊆ band ×ˢ (Prod.snd '' (A.terminal j).target) :=
      fun _ h => ⟨sub h.1,h.2⟩
    obtain ⟨g,h,y,w⟩:=P.smooth j
    exact ⟨g.mono mono,h.mono mono,y.mono mono,w.mono mono⟩
  positive j v h := P.positive j v ⟨sub h.1,h.2⟩
  angularChange j k same := by
    obtain ⟨φ,point,fields⟩:=P.angularChange j k same
    exact ⟨φ,point,fun q h s hs=>fields q h s (sub hs)⟩
  oldPositiveOuterRadius := P.oldPositiveOuterRadius

def c30rTod6TheOldAngleOfThisSamePositiveParameterFilling
    (P:C30RTod5OriginalAngularCapSeed R band)(one:1∈band):C30RTod5OriginalAngularCapSeed R ({1}:Set ℝ):=
  c30rTod6TheSameInstalledAngularBookRestrictedToAnActualSubband P {1} (by
    intro s h; rcases Set.mem_singleton_iff.mp h with rfl;exact one)

theorem c30rTod6_the_actual_singleton_seed_of_the_installed_deformation_keeps_the_same_chart_functions_and_the_same_physical_units_definitionally
    (P:C30RTod5OriginalAngularCapSeed R band)(one:1∈band):
    let O:=c30rTod6TheOldAngleOfThisSamePositiveParameterFilling P one
    O.Γ=P.Γ ∧ O.γ=P.γ ∧ O.Y=P.Y ∧ O.W=P.W ∧
    O.kind=P.kind ∧ O.scale=P.scale ∧ O.gapUnits=P.gapUnits ∧ O.timeUnits=P.timeUnits ∧ O.κ=P.κ:=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_singleton_seed_of_the_installed_deformation_keeps_the_same_chart_functions_and_the_same_physical_units_definitionally
