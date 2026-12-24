import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PACK_TRUE_ADM_HOLDER_COEFFICIENTS
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_REGISTER_SAME_HEIGHT

/-! All finite coefficient atoms and graph-height slots agree
with the same original written stationary metric and gradient.
This is the producer for the exact local residual comparison. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [Fintype ι]

set_option maxHeartbeats 1750000 in
theorem actualFilling_ADM_and_same_physical_height_read_closed_atom_interiors
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (T : ActualFillingHolderAtlas B ι) (α : ℝ) (α₀ : 0<α) (x₀ : B)
    (i : ι) (b : B) (Tb : T.chart i=A.chart b)
    (C : ActualFillingHolderCoefficientJets (T.core i) α)
    (R : ActualFillingHolderADMAtomsRead (T.core i) α (D.metric b) (D.shift b) C)
    (z : ℝ×ActualFillingNormalizedHolderDomain T α x₀)
    (x : T.core i) (X : x.val∈interior (T.core i))
    (j : ActualFillingPhysicalJetAtom) :
    (actualFillingHolderSamePhysicalAtoms T α x₀ i C j z).val.1 x=
      actualFillingWrittenGraphAtom (D.metricAt z.1 b) (actualFillingNativeGraphSlope A z.2.val.1 b)
        (actualFillingNativeADMRead b) j x.val := by
  let O : Opens SpaceModel := ⟨(A.chart b).target,(A.chart b).open_target⟩
  have ot : T.core i⊆O := by
    intro y Y
    have t := T.core_in_target i Y
    rw [Tb] at t
    exact t
  let h := fun y=>actualFillingADMShiftMatrix (D.metric b y) (D.shift b y) z.1
  let r := actualFillingNativeADMRead b
  let p := actualFillingNativeGraphSlope A z.2.val.1 b
  have G : (fun y=>D.metricAt z.1 b (r y))=h :=
    funext (actualFilling_native_ADM_metric_reads_same_spatial_slot D z.1 b)
  have pR (l : Ix3) : (fun y=>p (r y) l)=chartDirectional (endUnitAxis l) (z.2.val.1∘(T.chart i).symm) := by
    rw [Tb]
    funext y
    unfold p actualFillingNativeGraphSlope r actualFillingNativeADMRead
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have HC := actualFilling_Holder_adm_atoms_read_same_parameter_and_axis O (T.core i) α ot
    (D.metric b) (D.shift b) (D.smoothMetric b) (D.negative b) (D.smoothShift b) C R x z
  have V := actualFilling_native_global_slope_reads_same_true_chart_jet T α α₀ x₀ i z x.val X
  cases j with
  | literal a => exact actualFillingHolderLiteral_same_value α a x
  | inv a b =>
    change _=((D.metricAt z.1 _ (r x.val))⁻¹) a b
    rw [congrFun G]
    exact HC.1 a b
  | invAxis l a b =>
    change _=chartDirectional (endUnitAxis l) (fun y=>((D.metricAt z.1 _ (r y))⁻¹) a b) x.val
    rw [show (fun y=>((D.metricAt z.1 _ (r y))⁻¹) a b)=(fun y=>(h y)⁻¹ a b)
      from funext (fun y=>congrArg (fun m : Matrix Ix4 Ix4 ℝ=>m⁻¹ a b) (congrFun G y))]
    exact HC.2.1 l a b
  | sqrtVolume =>
    change _=Real.sqrt (-(D.metricAt z.1 b (r x.val)).det)
    rw [congrFun G]
    exact HC.2.2.1
  | volumeAxis l =>
    change _=chartDirectional (endUnitAxis l) (fun y=>Real.sqrt (-(D.metricAt z.1 b (r y)).det)) x.val
    rw [show (fun y=>Real.sqrt (-(D.metricAt z.1 b (r y)).det))=(fun y=>Real.sqrt (-(h y).det))
      from funext (fun y=>congrArg (fun m : Matrix Ix4 Ix4 ℝ=>Real.sqrt (-m.det)) (congrFun G y))]
    exact HC.2.2.2 l
  | slope l =>
    change _=(fun y=>p (r y) l) x.val
    rw [pR]
    exact V.1 l
  | slopeAxis k l =>
    change _=chartDirectional (endUnitAxis k) (fun y=>p (r y) l) x.val
    rw [pR]
    exact V.2 k l

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_ADM_and_same_physical_height_read_closed_atom_interiors
