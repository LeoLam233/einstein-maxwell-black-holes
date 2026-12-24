import C30RTod5TheActualHarmonicLogRecharterReadsAllTrueSecondMetricCoefficientColumnsOfTheSameOldCartesianEndR2
import C30RTod5TheActualHarmonicLogGramCongruenceAndItsFixedCompactDiagonalFactorsKeepEveryTrueDerivativeR2
import C30RTod5TheTrueLogHarmonicFarMetricProductPaysBothActualDerivativeOrdersWithTheSamePhysicalCoordinateFactor

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ
local notation "Dx" => normActualOrdinaryPartial

/-- The sixteen actual normalized physical metric slots and all their
first two derivative legs survive the true logarithmic spatial recut.
The uniform constant depends only on the fixed compact ratio buffer.
The same result applies to the difference from the original flat
Cartesian coefficients, before a maximal graph is substituted. -/
theorem c30rTod5_the_true_harmonic_log_Gram_transports_all_native_first_and_second_cartesian_slot_budgets_on_one_fixed_buffer
    (K:Set E)(Kc:IsCompact K)(kr:∀z∈K,0<axisRead 1 z):
    ∃ M≥1,∀(B:V→Mat)(O:Set V)(Oo:IsOpen O)(u:ℝ),0≤u→
      (∀i j,ContDiffOn ℝ ∞ (fun x=>B x i j) O)→
      MapsTo c30rTod5HarmonicLogSpatialReceiver K O→
      (∀z∈K,∀i j:Ix4,
        let f:=fun x:V=>B x i j
        let y:=c30rTod5HarmonicLogSpatialReceiver z
        |f y|≤u ∧ (∀k:Ix3,|graphDir (endUnitAxis k) f y|≤u) ∧
        ∀k l:Ix3,|graphDir (endUnitAxis l) (graphDir (endUnitAxis k) f) y|≤u)→
      ∀z∈K,∀i j:Ix4,let G:=c30rTod5HarmonicLogWrittenMetric B
        |G z i j|≤M*u ∧
        (∀k:Ix4,|graphMetricD G z (eAxis k) i j|≤M*u) ∧
        ∀k l:Ix4,|graphMetricDD G z (eAxis k) (eAxis l) i j|≤M*u:=by
  obtain ⟨A,A1,bank⟩:=
    c30rTod5_one_fixed_compact_positive_ratio_buffer_bounds_each_true_log_Gram_factor_and_all_its_first_and_second_coordinate_derivatives K Kc kr
  let M:=A*(1+3*A+A^2)
  have A0:0≤A:=zero_le_one.trans A1
  have M1:1≤M:=by
    dsimp [M]
    nlinarith only [A1,sq_nonneg A,mul_nonneg A0 (sq_nonneg A)]
  refine ⟨M,M1,?_⟩
  intro B O Oo u u0 Bs m native z Z i j G
  let ζ:=c30rTod5HarmonicLogSpatialReceiver
  let Pos:Set E:={w:E|0<axisRead 1 w}
  have Po:IsOpen Pos:=isOpen_Ioi.preimage (axisRead 1).continuous
  have ζS:ContDiffOn ℝ ∞ ζ Pos:=
    (c30rTod5_the_true_harmonic_log_receiver_has_the_original_three_Cartesian_legs_and_keeps_the_exact_four_dimensional_shape z (kr z Z)).2.1
  let R:=Pos∩ζ⁻¹' O
  have Ro:IsOpen R:=ζS.continuousOn.isOpen_inter_preimage Po Oo
  have zR:z∈R:=⟨kr z Z,m Z⟩
  have r1:R⊆Pos:=inter_subset_left
  let a:=c30rTod5HarmonicLogWrittenEntryFactor i j
  let f:=fun x:V=>B x i j
  let h:=f∘ζ
  have H:ContDiffOn ℝ ∞ h R:=(Bs i j).comp (ζS.mono r1) (fun _ p=>p.2)
  have aS:ContDiffOn ℝ ∞ a R:=
    (c30rTod5_the_actual_harmonic_log_column_factors_and_their_metric_entry_products_are_smooth_at_all_positive_ratios.2 i j).mono r1
  have cEq(k:Ix3):(fun w:E=>c30rTod5HarmonicLogSpatialLeg w k)=c30rTod5HarmonicLogWrittenEntryFactor k.succ 0:=by
    funext w
    fin_cases k <;> simp [c30rTod5HarmonicLogSpatialLeg,c30rTod5HarmonicLogWrittenEntryFactor,c30rTod5HarmonicLogAxisFactor]
  have c0(k:Ix3):|c30rTod5HarmonicLogSpatialLeg z k|≤A:=by
    change |(fun w:E=>c30rTod5HarmonicLogSpatialLeg w k) z|≤A
    rw [cEq k]
    exact (bank z Z k.succ 0).1
  have c1(k:Ix3)(l:Ix4):|Dx (fun w=>c30rTod5HarmonicLogSpatialLeg w k) (eAxis l) z|≤A:=by
    rw [cEq k]
    exact (bank z Z k.succ 0).2.1 l
  have q:=native z Z i j
  have first:=c30rTod5_the_cartesian_coefficient_in_the_same_log_room_reads_its_exact_time_and_spatial_first_derivatives f z (kr z Z)
    (((Bs i j).contDiffAt (Oo.mem_nhds (m Z))).differentiableAt (by simp))
  have second:=c30rTod5_the_true_harmonic_log_receiver_pays_the_actual_second_cartesian_derivatives_in_the_literal_four_coordinate_columns
    f O Oo (Bs i j) z (kr z Z) (m Z)
  have f1(k:Ix4):|Dx h (eAxis k) z|≤A*u:=by
    induction k using Fin.cases with
    | zero =>
      change |fderiv ℝ h z (eAxis 0)|≤_
      rw [first.1,abs_zero]
      positivity
    | succ k=>
      change |fderiv ℝ h z (eAxis k.succ)|≤_
      rw [first.2 k,abs_mul]
      exact mul_le_mul (c0 k) (q.2.1 k) (abs_nonneg _) A0
  have f2(k l:Ix4):|Dx (Dx h (eAxis k)) (eAxis l) z|≤(A+A^2)*u:=by
    induction k using Fin.cases with
    | zero=>
      change |fderiv ℝ (fun w:E=>fderiv ℝ h w (eAxis 0)) z (eAxis l)|≤_
      rw [second.1 l,abs_zero]
      positivity
    | succ k=>
      change |fderiv ℝ (fun w:E=>fderiv ℝ h w (eAxis k.succ)) z (eAxis l)|≤_
      rw [second.2 k l]
      have P:|Dx (fun w=>c30rTod5HarmonicLogSpatialLeg w k) (eAxis l) z*
          graphDir (endUnitAxis k) f (ζ z)|≤A*u:=by
        rw [abs_mul]
        exact mul_le_mul (c1 k l) (q.2.1 k) (abs_nonneg _) A0
      have Q:|Fin.cases (0:ℝ) (fun v:Ix3=>c30rTod5HarmonicLogSpatialLeg z v*
          graphDir (endUnitAxis v) (graphDir (endUnitAxis k) f) (ζ z)) l|≤A*u:=by
        induction l using Fin.cases with
        | zero=>change |(0:ℝ)|≤_;rw [abs_zero];positivity
        | succ v=>
          change |c30rTod5HarmonicLogSpatialLeg z v*graphDir (endUnitAxis v) (graphDir (endUnitAxis k) f) (ζ z)|≤_
          rw [abs_mul]
          exact mul_le_mul (c0 v) (q.2.2 k v) (abs_nonneg _) A0
      have S:|c30rTod5HarmonicLogSpatialLeg z k * Fin.cases (0:ℝ) (fun v:Ix3=>c30rTod5HarmonicLogSpatialLeg z v*
          graphDir (endUnitAxis v) (graphDir (endUnitAxis k) f) (ζ z)) l|≤A*(A*u):=by
        rw [abs_mul]
        exact mul_le_mul (c0 k) Q (abs_nonneg _) A0
      exact ((abs_add_le _ _).trans (add_le_add P S)).trans_eq (by ring)
  have p:=bank z Z i j
  have J:=c30rTod5_the_literal_product_of_a_physical_metric_entry_and_its_own_coordinate_factor_has_the_true_bounded_first_and_second_jet
    R Ro z zR a h aS H A u (A*u) ((A+A^2)*u) p.1 p.2.1 p.2.2 q.1 f1 f2
  have e0:A*u≤M*u:=by
    apply mul_le_mul_of_nonneg_right _ u0
    dsimp [M]
    nlinarith only [A0,sq_nonneg A,mul_nonneg A0 (sq_nonneg A)]
  have e1:A*(u+A*u)≤M*u:=by
    have h:A*(1+A)≤M:=by
      dsimp [M]
      nlinarith only [A0,sq_nonneg A,mul_nonneg A0 (sq_nonneg A)]
    calc
      _=A*(1+A)*u:=by ring
      _≤_:=mul_le_mul_of_nonneg_right h u0
  refine ⟨J.1.trans e0,fun k=>(J.2.1 k).trans e1,?_⟩
  intro k l
  exact (J.2.2 k l).trans_eq (by dsimp [M];ring)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_harmonic_log_Gram_transports_all_native_first_and_second_cartesian_slot_budgets_on_one_fixed_buffer
