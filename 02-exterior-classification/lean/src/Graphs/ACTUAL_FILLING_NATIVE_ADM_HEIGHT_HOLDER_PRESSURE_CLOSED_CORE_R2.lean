import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C2_LINEAR_PHYSICAL_CURRENT
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_HEIGHT_PHYSICAL_ATOMS_READ
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_LOCAL_SAME_POLYNOMIAL_RESIDUAL
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_GLOBAL_MAP_SAME_CURRENT_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_HOLDER_POSITIVE_COMPACT_MARGIN_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_GLOBAL_PRESSURE_FROM_FINITE_CORES_R4

/-! Spacelikeness is open in the same C² Hölder carrier,
including the chart-core boundaries. The positivity proof
uses no assumption that the stationary Killing field is timelike. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix Metric
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open EMClassification.Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [Fintype ι]

set_option maxHeartbeats 2450000 in
theorem actualFilling_own_Holder_pressure_equals_same_physical_closed_core
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (T : ActualFillingHolderAtlas B ι) (α : ℝ) (α₀ : 0<α) (x₀ : B)
    (hq : ∀ i,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (T.chart i) (T.chart i).source)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (i : ι) (b : B) (Tb : T.chart i=A.chart b)
    (dense : T.core i⊆closure (interior (T.core i)))
    (C : ActualFillingHolderCoefficientJets (T.core i) α)
    (R : ActualFillingHolderADMAtomsRead (T.core i) α (D.metric b) (D.shift b) C)
    (z : ℝ×ActualFillingNormalizedHolderDomain T α x₀) :
    let G := D.metricAt z.1 b
    let p := actualFillingNativeGraphSlope A z.2.val.1 b
    let r := actualFillingNativeADMRead b
    let P := (actualFillingPhysicalPressurePoly (X:=T.core i) α).eval α
      (fun j=>actualFillingHolderSamePhysicalAtoms T α x₀ i C j z)
    ∀ x : T.core i,P.val.1 x=stationaryGraphPressure G p (r x.val) := by
  intro G p r P
  let O := (A.chart b).target
  have base : T.core i⊆O := by
    intro x X
    have Y := T.core_in_target i X
    rwa [Tb] at Y
  let g := fun y=>G (r y)
  have e : g=fun y=>actualFillingADMShiftMatrix (D.metric b y) (D.shift b y) z.1 :=
    funext (actualFilling_native_ADM_metric_reads_same_spatial_slot D z.1 b)
  have gC (j k : Ix4) : ContDiffOn ℝ ∞ (fun x=>g x j k) O := by
    rw [e]
    exact actualFilling_ADM_shear_reads_smooth_stationary_field ⟨O,(A.chart b).open_target⟩
      (D.metric b) (D.shift b) (D.smoothMetric b) (D.smoothShift b) z.1 j k
  have n (x : SpaceModel) (X : x∈O) : (g x).det<0 :=
    (actualFilling_native_ADM_metric_same_negative_and_symmetric D z.1 b x X).1
  have hC := actualFilling_holder_carrier_is_same_physical_C2_height T α α₀ hq x₀ z.2
  have hC' (q : B) := actualFilling_written_scalar_C2_on_same_chart (A.chart q) (he q) (z.2.val.1:B→ℝ) hC
  have rR (q : B) (y : SpaceModel) (_ : y∈(A.chart q).target) :
      (actualAxisRepack (actualFillingNativeADMRead q y)).2=y := by
    unfold actualFillingNativeADMRead
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have pC := actualFilling_native_graph_slope_C1_from_same_C2_height A z.2.val.1 actualFillingNativeADMRead rR hC' b
  have dP : ContinuousOn (fun x=>stationaryGraphPressure G p (r x)) O := by
    intro y Y
    have T := (A.chart b).open_target.mem_nhds Y
    have DI (a b : Ix4) : DifferentiableAt ℝ (fun x=>(g x)⁻¹ a b) y :=
      ((actualMatrix_inverse_coefficient_contDiffOn O g gC (fun x X=>(n x X).ne) a b).contDiffAt T).differentiableAt (by simp)
    have DR : DifferentiableAt ℝ (fun x=>Real.sqrt (-(g x).det)) y :=
      ((((actualMatrix_det_contDiffOn O g gC).neg).sqrt (fun x X=>(neg_pos.mpr (n x X)).ne')).contDiffAt T).differentiableAt (by simp)
    have DP (j : Ix3) : DifferentiableAt ℝ (fun x=>p (r x) j) y :=
      ((pC j).contDiffAt T).differentiableAt (by simp)
    exact (actualFilling_physical_pressure_and_numerator_differentiable_on_same_chart (X':=SpaceModel)
      α G p r y DI DR DP (fun _=>0)).1.continuousAt.continuousWithinAt
  refine actualFilling_continuous_Holder_core_reads_dense_interior (T.core i) α dense P
    (fun x=>stationaryGraphPressure G p (r x)) (dP.mono base) ?_
  intro x X
  let F := fun j=>actualFillingHolderSamePhysicalAtoms T α x₀ i C j z
  let a := actualFillingWrittenGraphAtom G p r
  let q := fun (u : actualGraphHolderSubmodule (T.core i) α) (_ : SpaceModel)=>u.val.1 x
  have h := (actualFillingPhysicalPressurePoly (X:=T.core i) α).chartRead_matches_HolderEval α F a q x x.val
    (fun j=>(actualFilling_ADM_and_same_physical_height_read_closed_atom_interiors A D T α α₀ x₀ i b
      Tb C R z x X j).symm) (fun _=>rfl)
  rw [actualFillingPhysicalPressurePoly_same_original_value] at h
  exact h.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_own_Holder_pressure_equals_same_physical_closed_core
