import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PACK_TRUE_ADM_HOLDER_COEFFICIENTS
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PREPARED_PHYSICAL_SCHAUDER_COVER

/-! The already selected positive-radius core of the actual
compact inverse also supports every nonlinear stationary jet and
the reciprocal of its true fixed-volume density. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix Metric
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B]

omit [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B] in
theorem actualFilling_same_core_pays_true_reciprocal_fixed_volume
    (A : ActualSpatialMetricAtlas B) (p : B) (z : SpaceModel) (r α : ℝ)
    (r₁ : r≤1/2) (α₀ : 0<α) (α₁ : α≤1) (C : closedBall z r⊆(A.chart p).target) :
    ∃ ρ : actualGraphHolderSubmodule (closedBall z r) α,∀ x : closedBall z r,
      ρ.val.1 x=(actualHorizontalChartDensity (A.metric p) x.val)⁻¹ := by
  let O : Opens SpaceModel := ⟨(A.chart p).target,(A.chart p).open_target⟩
  let h := actualHorizontalChartDensity (A.metric p)
  have H : ContDiffOn ℝ ∞ h O :=
    (actualMatrix_det_contDiffOn (O:Set SpaceModel) (A.metric p) (A.metricSmooth p)).sqrt
      (fun x X=>(A.metricPositive p x X).ne')
  have d : ContDiffOn ℝ 1 (fun x=>(h x)⁻¹) O :=
    ((H.inv (fun x X=>(Real.sqrt_pos.mpr (A.metricPositive p x X)).ne')).of_le (by simp))
  exact actualFilling_pack_smooth_atom_on_same_spatial_core O z r α r₁ α₀ α₁ C _ d

theorem actualFilling_prepared_core_has_every_true_nonlinear_coefficient
    (A H : ActualSpatialMetricAtlas B) (w : B→ℝ) (α : ℝ)
    (α₀ : 0<α) (α₁ : α≤1) (J : ActualFillingPreparedPhysicalSchauderCover A H w α)
    (g : B→SpaceModel→Matrix Ix4 Ix4 ℝ) (Z : B→SpaceModel→Ix3→ℝ)
    (gc : ∀ b i j,ContDiffOn ℝ ∞ (fun y=>g b y i j) (A.chart b).target)
    (gn : ∀ b y,y∈(A.chart b).target→(g b y).det<0)
    (Zc : ∀ b i,ContDiffOn ℝ ∞ (fun y=>Z b y i) (A.chart b).target) (i : J.N) :
    ∃ (P : ActualFillingHolderCoefficientJets (J.core.core i) α)
      (ρ : actualGraphHolderSubmodule (J.core.core i) α),
      ActualFillingHolderADMAtomsRead (J.core.core i) α (g i.val) (Z i.val) P ∧
      ∀ y : J.core.core i,ρ.val.1 y=(actualHorizontalChartDensity (A.metric i.val) y.val)⁻¹ := by
  obtain ⟨r,_,rR,rc⟩ := J.coreRadius i
  let p := i.val
  let z := A.chart p p
  let O : Opens SpaceModel := ⟨(A.chart p).target,(A.chart p).open_target⟩
  have wR := J.Rsmall p
  have r₁ : r≤1/2 := by linarith only [rR,wR]
  have C : closedBall z r⊆O := by
    intro y Y
    have Y' : y∈J.core.core i := by rwa [rc]
    have L := J.core.core_in_target i Y'
    rwa [J.chartRead i] at L
  have L := actualFilling_pack_all_same_adm_Holder_coefficients O z r α r₁ α₀ α₁ C (g p) (Z p)
    (gc p) (gn p) (Zc p)
  have R := actualFilling_same_core_pays_true_reciprocal_fixed_volume A p z r α r₁ α₀ α₁ C
  rw [rc]
  obtain ⟨P,Pp⟩ := L
  obtain ⟨ρ,Rr⟩ := R
  exact ⟨P,ρ,Pp,Rr⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_core_pays_true_reciprocal_fixed_volume
#print axioms EMClassification.Tod4.actualFilling_prepared_core_has_every_true_nonlinear_coefficient
