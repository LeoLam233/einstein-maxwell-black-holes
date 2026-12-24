import integration_tod3.StationaryActualFlowboxRicci
import integration_tod3.StationaryActualChartTimeJets
import TOD4_METRIC_PARTIAL_RAISED_R3
import TOD2_NORM_CURVATURE_RICCI_LINK_R2

/-! The witness for the Ricci chart computation is the same
stationary metric. Its coordinate contraction, compatibility,
Killing jet, and Ricci(T) come from the true Christoffel symbol. -/
namespace EMClassification.Tod3.StationaryRicci
open Filter Tod4
open scoped BigOperators Topology
noncomputable section

def writtenGamma (g : Cov2) (x : SpaceTimeModel) : Conn :=
  fun a b c=>christoffel g x a b c

def writtenMatrix (g : Cov2) (x : SpaceTimeModel) : Cov₂ := fun i j=>g x i j

def writtenPartialMatrix (g : Cov2) (x : SpaceTimeModel) : I→Cov₂ :=
  fun d i j=>chartPartial (fun y=>g y i j) x d

def writtenStationaryY (g : Cov2) (x : SpaceTimeModel) : Cov :=
  stationaryLowerTime (writtenMatrix g x)

def writtenStationaryGradY (g : Cov2) (x : SpaceTimeModel) : Cov₂ :=
  covDOne (writtenGamma g x) (writtenStationaryY g x)
    (fun d i=>chartPartial (fun y=>writtenStationaryY g y i) x d)

def writtenStationaryGradT (g : Cov2) (x : SpaceTimeModel) : I→I→ℝ :=
  stationaryGradTime (writtenGamma g x)

theorem actual_writtenMetric_symm (g : Cov2) (x : SpaceTimeModel)
    (H : MetricConnectionAt g x) (i j : I) : g x i j=g x j i := by
  simpa only [chartB_axes] using H.symm (eAxis i) (eAxis j)

theorem actual_writtenGamma_torsion (g : Cov2) (x : SpaceTimeModel)
    (H : MetricConnectionAt g x) (a b c : I) : writtenGamma g x a b c=writtenGamma g x a c b := by
  simpa only [writtenGamma,norm_chartGamma_axes] using
    congrArg (fun v : SpaceTimeModel=>v a) (H.torsion (eAxis b) (eAxis c))

theorem actual_writtenMetric_compatible (g : Cov2) (x : SpaceTimeModel)
    (H : MetricConnectionAt g x) (d i j : I) :
    writtenPartialMatrix g x d i j=
      ∑ a,(writtenGamma g x a d i*g x a j+writtenGamma g x a d j*g x i a) := by
  have E := congrArg (fun Q : Matrix I I ℝ=>Q i j) (trueMetricPartial_reads_connectionMatrix g x d H)
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,chartMatrixPartial,
    chartConnectionMatrix,norm_chartGamma_axes] at E
  unfold writtenPartialMatrix
  rw [E,Finset.sum_add_distrib]
  unfold writtenGamma
  congr 1
  apply Finset.sum_congr rfl; intro a _
  ring

theorem actual_writtenCovDMetric_zero (g : Cov2) (x : SpaceTimeModel)
    (H : MetricConnectionAt g x) (d i j : I) :
    covDTwo (writtenGamma g x) (writtenMatrix g x) (writtenPartialMatrix g x) d i j=0 := by
  unfold covDTwo writtenMatrix
  rw [actual_writtenMetric_compatible g x H]
  ring

theorem actual_stationaryLowerTime_raises (g : Cov2) (x : SpaceTimeModel)
    (H : MetricConnectionAt g x) (hInv : IsUnit (g x).det) (i : I) :
    raise (fun a b=>((g x)⁻¹) a b) (writtenStationaryY g x) i=stationTime i := by
  have h := congrArg (fun Q : Matrix I I ℝ=>Q i 0) (Matrix.nonsing_inv_mul (g x) hInv)
  simp only [Matrix.mul_apply,Matrix.one_apply] at h
  unfold raise writtenStationaryY stationaryLowerTime writtenMatrix stationTime
  simp_rw [actual_writtenMetric_symm g x H 0]
  exact h

theorem actual_writtenStationaryGradY (g : Cov2) (x : SpaceTimeModel)
    (H : MetricConnectionAt g x) (d i : I) :
    writtenStationaryGradY g x d i=stationaryGradLowerTime (writtenMatrix g x) (writtenGamma g x) d i := by
  exact actual_stationary_y_gradient (writtenMatrix g x) (writtenPartialMatrix g x) (writtenGamma g x)
    (actual_writtenMetric_compatible g x H) d i

theorem actual_writtenStationaryGradY_skew (g : Cov2) (x : SpaceTimeModel)
    (H : MetricConnectionAt g x) (hStation : ∀ i j,writtenPartialMatrix g x 0 i j=0) (i j : I) :
    writtenStationaryGradY g x i j= -writtenStationaryGradY g x j i := by
  rw [actual_writtenStationaryGradY g x H,actual_writtenStationaryGradY g x H]
  exact actual_stationary_time_Killing (writtenMatrix g x) (writtenPartialMatrix g x) (writtenGamma g x)
    (actual_writtenMetric_compatible g x H) hStation (actual_writtenMetric_symm g x H)
    (actual_writtenGamma_torsion g x H) i j

theorem actual_writtenStationaryGradT_raises (g : Cov2) (x : SpaceTimeModel)
    (H : MetricConnectionAt g x) (hInv : IsUnit (g x).det) (i b : I) :
    writtenStationaryGradT g x i b =
      raise (fun a b=>((g x)⁻¹) a b) (writtenStationaryGradY g x b) i := by
  rw [show (writtenStationaryGradY g x b)=(stationaryGradLowerTime (writtenMatrix g x) (writtenGamma g x) b) from
    funext (actual_writtenStationaryGradY g x H b)]
  let Q := (g x)⁻¹
  let Γ := writtenGamma g x
  have hqid (k : I) : (∑ a,Q i a*g x a k)=(if i=k then 1 else 0) := by
    have h := congrArg (fun A : Matrix I I ℝ=>A i k) (Matrix.nonsing_inv_mul (g x) hInv)
    simpa only [Matrix.mul_apply,Matrix.one_apply] using h
  change Γ i b 0=(∑ a,Q i a*(∑ k, Γ k b 0*g x k a))
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have E (k : I) :
      (∑ a,Q i a*(Γ k b 0*g x k a))=Γ k b 0*(if i=k then 1 else 0) := by
    rw [←hqid,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [actual_writtenMetric_symm g x H k a]
    ring
  simp only [E,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem actual_stationaryMetric_chart_receipt
    (g : Cov2) (U : Set SpaceTimeModel) (hU : IsOpen U) (x : SpaceTimeModel) (hx : x∈U)
    (H : MetricConnectionAt g x)
    (hStation : ∀ i j,translationInvariantOn (eAxis 0) (fun y=>g y i j) U)
    (hDiff : ∀ i j,DifferentiableOn ℝ (fun y=>g y i j) U)
    (hDiffΓ : ∀ a i j,DifferentiableOn ℝ (fun y=>christoffel g y a i j) U) (b : I) :
    (∀ i j,writtenStationaryGradY g x i j= -writtenStationaryGradY g x j i) ∧
    (∑ i,covDEndomorphism (writtenGamma g x) (writtenStationaryGradT g x)
      (fun d i k=>chartPartial (fun y=>writtenStationaryGradT g y i k) x d) i i b)=ricci g x b 0 := by
  constructor
  · apply actual_writtenStationaryGradY_skew g x H
    intro i j
    exact actual_translationInvariant_direction_zero _ _ U hU (hStation i j) (hDiff i j) x hx
  · exact actual_stationary_gradT_Ricci g x b (actual_writtenGamma_torsion g x H)
      (actual_stationary_christoffel_time_zero g U hU hStation hDiff hDiffΓ x hx)

#print axioms actual_writtenCovDMetric_zero
#print axioms actual_stationaryLowerTime_raises
#print axioms actual_writtenStationaryGradT_raises
#print axioms actual_stationaryMetric_chart_receipt
end
end EMClassification.Tod3.StationaryRicci

