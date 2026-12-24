import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_HEIGHT_PRESSURE_OPEN_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_LOCAL_HOLDER_PHYSICAL_ATOMS_ROW_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PREPARED_TRUE_NONLINEAR_COEFFICIENTS_R2

/-! Construct the actual nonlinear operator on the chosen finite
compact filling chart space, retaining the same physical equation
throughout the open neighborhood of the spacelike base height. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix Metric ContinuousLinearMap
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [Fintype ι]

set_option synthInstance.maxHeartbeats 350000 in
set_option maxHeartbeats 2500000 in
theorem actualFilling_native_ADM_local_Holder_residual_really_is_same_global_current
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (T : ActualFillingHolderAtlas B ι) (α : ℝ) (α₀ : 0<α) (x₀ : B)
    (hq : ∀ i,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (T.chart i) (T.chart i).source)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (i : ι) (b : B) (Tb : T.chart i=A.chart b)
    (dense : T.core i⊆closure (interior (T.core i)))
    (compact : IsCompact (T.core i : Set SpaceModel)) (ne : (T.core i : Set SpaceModel).Nonempty)
    (C : ActualFillingHolderCoefficientJets (T.core i) α)
    (R : ActualFillingHolderADMAtomsRead (T.core i) α (D.metric b) (D.shift b) C)
    (ρ : actualGraphHolderSubmodule (T.core i) α)
    (ρR : ∀ y : T.core i,ρ.val.1 y=(actualHorizontalChartDensity (A.metric b) y.val)⁻¹)
    (z : ℝ×ActualFillingNormalizedHolderDomain T α x₀)
    (Z : D.pressureAdmissible z.1 z.2.val.1)
    (s : ℝ×ActualFillingNormalizedHolderDomain T α x₀→ActualFillingC2RegisteredGraphData A)
    (good : ∀ᶠ v in 𝓝 z,(s v).G=D.metricAt v.1 ∧
      (s v).read=actualFillingNativeADMRead ∧ (s v).slope=actualFillingNativeGraphSlope A v.2.val.1) :
    ∃ R : (ℝ×ActualFillingNormalizedHolderDomain T α x₀)→actualGraphHolderSubmodule (T.core i) α,
      ActualFillingHasStrictHolderDerivative α z R ∧
      ∀ᶠ v in 𝓝 z,∀ x : T.core i,x.val∈interior (T.core i)→
        (R v).val.1 x=(s v).residual ((T.chart i).symm x.val) := by
  let _ : CompactSpace (T.core i) := isCompact_iff_compactSpace.mp compact
  obtain ⟨x₁,xX⟩ := ne
  let _ : Nonempty (T.core i) := ⟨⟨x₁,xX⟩⟩
  let E := ℝ×ActualFillingNormalizedHolderDomain T α x₀
  let a : ActualFillingPhysicalJetAtom→E→actualGraphHolderSubmodule (T.core i) α :=
    actualFillingHolderSamePhysicalAtoms T α x₀ i C
  let W : Set (T.core i) := {x|x.val∈interior (T.core i)}
  have cp (x : T.core i) : x.val∈(A.chart b).target := by
    have g := T.core_in_target i x.property
    rwa [Tb] at g
  have P (x : T.core i) :
      0<((actualFillingPhysicalPressurePoly (X:=T.core i) α).eval α (fun j=>a j z)).val.1 x := by
    have e := actualFilling_own_Holder_pressure_equals_same_physical_closed_core A D T α α₀ x₀ hq he
      i b Tb dense C R z x
    change ((actualFillingPhysicalPressurePoly (X:=T.core i) α).eval α (fun j=>a j z)).val.1 x=_ at e
    rw [e]
    exact Z b x.val (cp x)
  have J : ∀ j,ActualFillingHasStrictHolderDerivative α z (a j) :=
    actualFilling_Holder_atoms_of_same_filling_are_strict_after_physical_writing T α x₀ i C z
  have rows : ∀ᶠ v in 𝓝 z,∀ x∈W,∀ j,
      (a j v).val.1 x=actualFillingWrittenGraphAtom ((s v).G b) ((s v).slope b) ((s v).read b) j x.val := by
    filter_upwards [good] with v V x X j
    rw [V.1,V.2.1,V.2.2]
    exact actualFilling_ADM_and_same_physical_height_read_closed_atom_interiors
      A D T α α₀ x₀ i b Tb C R v x X j
  have H := actualFilling_native_Holder_same_pressure_and_physical_values_give_strict_meancurrent_row
    (E:=E) A b Subtype.val W (fun x _=>cp x) α α₀ z a J P ρ (fun x _=>ρR x) s rows
  obtain ⟨F,FD,Fr⟩ := H
  refine ⟨F,FD,?_⟩
  filter_upwards [Fr] with v Vr x X
  rw [Tb]
  exact Vr x X

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_ADM_local_Holder_residual_really_is_same_global_current
