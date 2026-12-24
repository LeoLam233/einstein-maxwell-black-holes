import C30RSeat03AFCollar
import integration_tod3.RestActualOriginalPhysicalEndReceipt
import integration_tod3.RestActualOriginalOrbitGammaTail
import integration_tod3.RestActualOriginalWholeStationaryHarmonic
import integration_tod3.RestActualOriginalGraphTimeShear

open Set Filter Function Metric Matrix MeasureTheory
open scoped Topology Matrix BigOperators Manifold ContDiff
namespace EMClassification.Tod4
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.RestNewton
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The interpolation on the AF annulus. A cutoff of the form χ(x/R) as in the
manuscript is covered, and outside its transition no equality of metrics is lost. -/
def c30rOriginalAFFlatCut (g : Cov2) (χ : SpaceModel→ℝ) : Cov2 := fun z=>
  c30rAFMinkowski + χ (normOriginalRestDensitySpatialCL z) • (g z-c30rAFMinkowski)

theorem c30r_afflat_cut_reads_original_or_exact_flat
    (g : Cov2) (χ : SpaceModel→ℝ) (z : SpaceTimeModel) :
    (χ (normOriginalRestDensitySpatialCL z)=1 → c30rOriginalAFFlatCut g χ z=g z) ∧
    (χ (normOriginalRestDensitySpatialCL z)=0 → c30rOriginalAFFlatCut g χ z=c30rAFMinkowski) := by
  constructor <;> intro h <;> simp [c30rOriginalAFFlatCut,h]

/-- In the actual stationary chart selected by the original spacetime the complete
two-rate covariant bound holds on every time fiber and for *every* flat cutoff.
No inverse metric, AF receipt, mass, or decay estimate is requested from the user. -/
theorem c30r_original_H_itself_pays_AFFalloff_on_all_filling_annuli
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) :
    ∃ D : RestActualOriginalPhysicalEndReceipt H τ, ∃ R>max D.cutRadius 1,
      ∃ A≥0, ∃ K≥0, ∀ (χ : SpaceModel→ℝ), (∀ x,χ x∈Icc (0:ℝ) 1) →
        ∀ x : SpaceModel,R<‖x‖ → ∀ t : ℝ,
          let g := c30rOriginalAFFlatCut D.A.toPhysicalChart.metric χ (restTimeWrittenSlice t x)
          |g 0 0+1|≤A/‖x‖ ∧
          (∀ i j : Ix3,|g i.succ j.succ-(if i=j then (1:ℝ) else 0)|≤A/‖x‖) ∧
          (∀ i : Ix3,|g i.succ 0|≤K*actualOuterGraphShiftL2Majorant x) := by
  obtain ⟨D⟩ := rest_mass_actual_original_input_has_one_physical_ADM_twist_and_product H τ
  obtain ⟨A,hA,pure⟩ := rest_actual_critical_native_state_has_common_pure_C1 D.critical
  obtain ⟨B,hB,fine⟩ := rest_actual_true_critical_log_zeroth_first_uniform D.critical
  let R := max (max D.cutRadius (Real.exp 1)) (max (2*D.critical.radius) 2)+1
  have R1 : max D.cutRadius 1<R := by
    let a := max D.cutRadius (Real.exp 1)
    have h : max D.cutRadius 1 ≤ a := max_le_max_left _ (by simpa using Real.one_le_exp (x:=1) (by norm_num))
    exact h.trans_lt (lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one)
  refine ⟨D,R,R1,A,hA,2*B,by positivity,?_⟩
  intro χ cut x hx t g
  let y := restTimeWrittenSlice τ x
  let z := restTimeWrittenSlice t x
  let C := D.A.toPhysicalChart
  have r2 : max (2*D.critical.radius) 2<‖x‖ := by
    exact (lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one).trans hx
  have r1 : 1<‖x‖ := ((le_max_right D.cutRadius 1).trans_lt R1).trans hx
  have r0 := zero_lt_one.trans r1
  have rE : Real.exp 1<‖x‖ := ((le_max_right D.cutRadius (Real.exp 1)).trans_lt
    (lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one)).trans hx
  have log1 : 1≤Real.log ‖x‖ := by rw [←Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) rE.le
  let trueRoom := (restMassActualSameOriginalWholeStationaryShear H τ D D.cutRadius le_rfl).toPhysicalChart
  have single (w : ℝ) : restTimeWrittenSlice w x∈normActualRestPhysicalFarCoordinates D.cutRadius := by
    change D.cutRadius<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice w x)‖
    rw [rest_mass_actual_harmonic_slice_density_projection]
    exact ((le_max_left D.cutRadius 1).trans_lt R1).trans hx
  have eqm : trueRoom.metric = C.metric :=
    (rest_mass_actual_same_original_whole_stationary_chart_literal_fields H τ D D.cutRadius le_rfl).1
  have time : C.metric z = C.metric y := by
    rw [←eqm]
    exact rest_actual_graph_original_metric_constant_along_true_time_fiber trueRoom x τ t (fun w _=>single w)
  have slot (i j : Ix4) :
      g i j-c30rAFMinkowski i j=χ x*(C.metric y i j-c30rAFMinkowski i j) := by
    change (c30rAFMinkowski + χ (normOriginalRestDensitySpatialCL (restTimeWrittenSlice t x)) •
      (C.metric z-c30rAFMinkowski)) i j-c30rAFMinkowski i j=_
    rw [rest_mass_actual_harmonic_slice_density_projection,time]
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]; ring
  have shrink (i j : Ix4) :
      |g i j-c30rAFMinkowski i j|≤|C.metric y i j-c30rAFMinkowski i j| := by
    rw [slot,abs_mul,abs_of_nonneg (cut x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (cut x).2
  have fe : (originalRestFlatMetric : Matrix Ix4 Ix4 ℝ)=c30rAFMinkowski := by
    unfold originalRestFlatMetric c30rAFMinkowski
    congr 1
    funext i; fin_cases i <;> norm_num
  have p := pure x ((max_le_max le_rfl (by norm_num : (1:ℝ)≤2)).trans_lt r2)
  have p' (i j : Ix4) : |g i j-c30rAFMinkowski i j|≤A/‖x‖ := by
    apply (shrink i j).trans
    rw [←fe]
    exact (p (.inl (i,j))).1
  have zero (i : Ix3) : c30rAFMinkowski i.succ 0=0 := by simp [c30rAFMinkowski,Matrix.diagonal_apply]
  constructor
  · simpa [c30rAFMinkowski] using p' 0 0
  constructor
  · intro i j; simpa [c30rAFMinkowski,Matrix.diagonal_apply] using p' i.succ j.succ
  · intro i
    have q := (fine x r2 (.inl (i.succ,0))).1
    change |C.state τ (.inl (i.succ,0)) x - D.critical.coefficient (.inl (i.succ,0))*‖x‖⁻¹|≤_ at q
    rw [(D.criticalMixed i).2,zero_mul,sub_zero] at q
    have small : |C.metric y i.succ 0-c30rAFMinkowski i.succ 0|≤B*((1+Real.log ‖x‖)/‖x‖^2) := by rw [←fe]; exact q
    have E := (shrink i.succ 0).trans small
    rw [zero,sub_zero] at E
    rw [actualOuterGraphShiftL2Majorant,indicator_of_mem (show x∈{x : SpaceModel | 1<‖x‖} from r1)]
    have rpow : ‖x‖^(-2:ℝ)=(‖x‖^2)⁻¹ := by rw [Real.rpow_neg r0.le]; norm_num
    rw [rpow]
    calc
      _ ≤ B*((1+Real.log ‖x‖)/‖x‖^2) := E
      _ ≤ B*((2*Real.log ‖x‖)/‖x‖^2) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith only [log1]) (sq_nonneg _)) hB
      _ = _ := by ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_original_H_itself_pays_AFFalloff_on_all_filling_annuli
