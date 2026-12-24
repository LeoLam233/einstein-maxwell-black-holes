import C30RTod5OneNativeSharpFamily
import C30RTod5OriginalADMCollarDeterminesItsOwnLorentzFrameR2
import TOD4_TOD5_GRAPH_ACTUAL_THE_ORIGINAL_FILLED_STATIONARY_METRIC_ITSELF_PRODUCES_ITS_TRUE_STATIC_BASE_SHIFT_AND_EXACT_ADM_HOMOTOPY_R4

namespace EMClassification.Tod4
open Set Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform
open scoped ContDiff Topology
noncomputable section

/-- The genuine compact filling at physical parameter one itself
generates the entire original auxiliary ADM shift homotopy, on the
very same charted double. Its frame, temporal clock and zero
cross entries come from its own physical tensor. Its full-shift
end reads exactly the sharp tensor at one, including all mixed
slots, so that its actual maximal solution is the sharp seed. -/
theorem c30rTod5_the_stationary_sharp_filling_at_one_produces_its_own_original_ADM_atlas_and_exact_old_homotopy
    {B : Type*} [TopologicalSpace B] (A : ActualSpatialMetricAtlas B)
    (F : C30RTod5ActualSameFillingSharpFamily A)
    (time : ∀ p y,y∈(A.chart p).target→((F.G 1 p y)⁻¹) 0 0<0)
    (lor : ∀ p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (F.G 1 p y) a b=graphMinkowskiPair (J a) (J b)) :
    ∃ D : ActualFillingNativeADMAtlas A,
      (∀ p y,D.shift p y=actualFillingReadOriginalADMShift (F.G 1 p y)) ∧
      (∀ p y,D.metricAt 1 p (actualFillingNativeADMRead p y)=F.G 1 p y) ∧
      (∀ μ p y,y∈(A.chart p).target→((D.metricAt μ p (actualFillingNativeADMRead p y))⁻¹) 0 0<0) ∧
      (∀ p y,y∈(A.chart p).target→∀ i : Ix3,((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0) ∧
      ∀ μ p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 (D.metricAt μ p (actualFillingNativeADMRead p y)) a b=
          graphMinkowskiPair (J a) (J b) := by
  obtain ⟨D,shift,one,inv,cross⟩ :=
    actualFilling_the_same_real_filled_temporal_stationary_metric_produces_the_true_zero_and_one_ADM_metric_endpoints
      A (F.G 1) (F.smooth 1) (F.negative 1) (F.symmetric 1) time F.transition (F.sameMetric 1)
  refine ⟨D,shift,one,fun μ p y Y=>(inv μ p y Y).symm ▸ time p y Y,cross,?_⟩
  intro μ p y Y
  let z := actualFillingNativeADMRead p y
  let Z := D.shift p y
  let G := F.G 1 p y
  let J := actualFillingADMShear Z (μ-1)
  have μread : D.metricAt μ p z=actualFillingADMShiftMatrix G Z (μ-1) := by
    have G₁ : G=D.metricAt 1 p z := (one p y).symm
    rw [G₁]
    simp only [z,actualFilling_native_ADM_metric_reads_same_spatial_slot]
    rw [actualFilling_true_original_ADM_shear_changes_only_the_same_shift_parameter,show (1:ℝ)+(μ-1)=μ by ring]
  have C : D.metricAt μ p z=J.transpose*G*J := by
    rw [μread]
    change (1:ℝ) • (J.transpose*G*J)=_
    exact one_smul ℝ _
  have D₀ : IsUnit (D.metric p y).det := isUnit_iff_ne_zero.mpr (D.negative p y Y).ne
  have det : (D.metricAt μ p z).det<0 := by
    simp only [z,actualFilling_native_ADM_metric_reads_same_spatial_slot]
    rw [(actualFilling_shift_same_true_density_and_inverse_time_slot (D.metric p y) (D.shift p y) μ D₀).1]
    exact D.negative p y Y
  have I : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro bad
    rw [C,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,bad,zero_mul] at det
    simp at det
  obtain ⟨E,Er⟩ := c30rLead14_written_nonsingular_matrix_is_its_own_continuous_coordinate_equiv J I
  obtain ⟨F₀,LF⟩ := lor p y Y
  refine ⟨E.trans F₀,?_⟩
  intro a b
  change actualFillingPair4 (D.metricAt μ p z) a b=graphMinkowskiPair (F₀ (E a)) (F₀ (E b))
  rw [C,actualFilling_matrix_pair_same_congruence,←Er,←Er]
  exact LF (E a) (E b)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_stationary_sharp_filling_at_one_produces_its_own_original_ADM_atlas_and_exact_old_homotopy
