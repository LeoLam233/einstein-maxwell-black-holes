import integration_tod3.RestActualOriginalNativeProductHarmonicMetric
import integration_tod3.RestActualWholeTubeSameCritical
import integration_tod3.RestActualTwistCriticalAssembly
import C30RTod5ActualAnnularSwitchKeepsTheTrueModelTravelDirectionR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_native_pair_change_across_all_literal_metric_slots
    (g h : Matrix Ix4 Ix4 ℝ) (K : ℝ) (z w : SpaceTimeModel)
    (D : ∀ i j,|g i j-h i j|≤K) (Z : ∀ i,|z i|≤1) (W : ∀ i,|w i|≤1) :
    |actualFillingPair4 g z w-actualFillingPair4 h z w|≤16*K := by
  classical
  have E : actualFillingPair4 g z w-actualFillingPair4 h z w=
      ∑ i : Ix4,(∑ j : Ix4,(g i j-h i j)*z j)*w i := by
    unfold actualFillingPair4
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←sub_mul,←Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact (sub_mul _ _ _).symm
  have abs_bound (u : Ix4→ℝ) (P : ℝ) (H : ∀ i,|u i|≤P) : |∑ i,u i|≤4*P := by
    calc
      _ ≤ ∑ i,|u i| := by simpa only [Real.norm_eq_abs] using (norm_sum_le (s:=Finset.univ) u)
      _ ≤ ∑ _ : Ix4,P := Finset.sum_le_sum (fun i _=>H i)
      _ = _ := by simp
  rw [E]
  refine (abs_bound _ (4*K) ?_).trans_eq (by ring)
  intro i
  rw [abs_mul]
  have S : |∑ j : Ix4,(g i j-h i j)*z j|≤4*K := abs_bound _ K (fun j=>by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Z j)).trans (D i j))
  exact (mul_le_of_le_one_right (abs_nonneg _) (W i)).trans S

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}

/-- The far model is written in the same harmonic ADM chart which
was selected from the original physical receipt. These are estimates
for the actual old spacetime metric, uniformly over all translated
time levels and all angular labels. The first derivative is that of
the actual fixed Cartesian coefficient, not of a rescaled error
chosen after the spherical cut. The time axis at each physical event
is the stationary unit assigned by the very same receipt. -/
theorem c30rTod5_the_actual_original_harmonic_retained_outer_end_pays_its_flat_metric_and_first_slots_in_one_physical_stationary_tube
    (D : RestActualOriginalPhysicalEndReceipt H τ) (R : ℝ) (RD : D.cutRadius≤R) (RP : D.productRadius≤R)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (et : e.target={y | R<‖y‖})
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
        restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) :
    let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiffOn (𝓘(ℝ,SpaceModel)) CutModel ∞ e.symm e.target →
    ∃ A≥0,∃ S≥R,
      let C := (restMassActualSameOriginalWholeStationaryShear H τ D R RD).toPhysicalChart
      let F := restMassActualNativeSpacetimeTensorPull (fun q=>(restMassActualProductChartRead D.product e D.a⁻¹ q).val) H.g
      (∀ x : SpaceModel,S<‖x‖→∀ t : ℝ,
        let q := restTimeWrittenSlice t x
        F q=C.metric q ∧ F q 0 0≤ -(1/2:ℝ) ∧
        (∀ i j,|F q i j-originalRestFlatMetric i j|≤A/‖x‖ ∧
          ∀ k : Ix3,|graphDir (endUnitAxis k) (fun y=>F (restTimeWrittenSlice t y) i j) x|≤A/‖x‖^2) ∧
        ∀ v w : SpaceTimeModel,(∀ i,|v i|≤1)→(∀ i,|w i|≤1)→
          |actualFillingPair4 (F q) v w-actualFillingPair4 originalRestFlatMetric v w|≤16*(A/‖x‖)) := by
  intro inst he
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := inst
  let C := (restMassActualSameOriginalWholeStationaryShear H τ D R RD).toPhysicalChart
  let F := restMassActualNativeSpacetimeTensorPull (fun q=>(restMassActualProductChartRead D.product e D.a⁻¹ q).val) H.g
  let L := restMassActualWholeTubeCriticalData H τ D R RD
  obtain ⟨A,A₀,price⟩ := rest_actual_critical_native_state_has_common_pure_C1 L
  let S := max R (max (2*L.radius) (max 2 (2*A)))
  have RS : R≤S := le_max_left _ _
  have u (x : SpaceModel) (X : R<‖x‖) (t : ℝ) :
      restTimeWrittenSlice t x∈normActualRestPhysicalFarCoordinates R := by
    change R<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice t x)‖
    rwa [rest_mass_actual_harmonic_slice_density_projection]
  have Fread := rest_mass_actual_native_product_metric_reads_same_harmonic_fields H τ D R RD RP e cut he
  have h (x : SpaceModel) (X : R<‖x‖) (t : ℝ) :
      F (restTimeWrittenSlice t x)=C.metric (restTimeWrittenSlice τ x) := by
    have xt : restActualGraphProjection (restTimeWrittenSlice t x)∈e.target := by
      rw [rest_actual_graph_projection_slice,et]
      exact X
    have a : F (restTimeWrittenSlice t x)=C.metric (restTimeWrittenSlice t x) := Fread ⟨xt,u x X t⟩
    exact a.trans (rest_actual_graph_original_metric_constant_along_true_time_fiber C x τ t (fun b _=>u x X b))
  refine ⟨A,A₀,S,RS,?_⟩
  intro C' F' x xs t q
  have X : R<‖x‖ := RS.trans_lt xs
  have r₂ : 2<‖x‖ := ((le_max_left _ _).trans ((le_max_right (2*L.radius) _).trans (le_max_right R _))).trans_lt xs
  have rA : 2*A<‖x‖ := ((le_max_right _ _).trans ((le_max_right (2*L.radius) _).trans (le_max_right R _))).trans_lt xs
  have rr : max (2*L.radius) (max (2:ℝ) (2*A))<‖x‖ :=
    (show max (2*L.radius) (max (2:ℝ) (2*A))≤S from le_max_right R _).trans_lt xs
  have rL : max (2*L.radius) 1<‖x‖ :=
    (max_le_max le_rfl ((by norm_num : (1:ℝ)≤2).trans (le_max_left _ _))).trans_lt rr
  have d (i j : Ix4) : |F q i j-originalRestFlatMetric i j|≤A/‖x‖ := by
    rw [show F q=C.metric (restTimeWrittenSlice τ x) from h x X t]
    exact (price x rL (.inl (i,j))).1
  have exc (i j : Ix4) :
      (fun y=>F (restTimeWrittenSlice t y) i j)=ᶠ[𝓝 x]
        (fun y=>C.state τ (.inl (i,j)) y+originalRestFlatMetric i j) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds X] with y Y
    rw [h y Y t]
    change _=(C.metric (restTimeWrittenSlice τ y) i j-originalRestFlatMetric i j)+originalRestFlatMetric i j
    rw [sub_add_cancel]
  have first (i j : Ix4) (k : Ix3) :
      |graphDir (endUnitAxis k) (fun y=>F (restTimeWrittenSlice t y) i j) x|≤A/‖x‖^2 := by
    have S : DifferentiableAt ℝ (C.state τ (.inl (i,j))) x :=
      (((rest_original_stationary_state_smooth C τ (.inl (i,j)) {y:SpaceModel | R<‖y‖}
        (fun y Y=>u y Y τ)) x X).contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds X)).differentiableAt (by simp)
    unfold graphDir
    rw [(exc i j).fderiv_eq,(S.hasFDerivAt.add_const (originalRestFlatMetric i j)).fderiv]
    exact (price x rL (.inl (i,j))).2 k
  refine ⟨Fread ⟨?_,u x X t⟩,?_,fun i j=>⟨d i j,first i j⟩,?_⟩
  · change restActualGraphProjection (restTimeWrittenSlice t x)∈e.target
    rw [rest_actual_graph_projection_slice,et]
    exact X
  · have M := d 0 0
    have flat : originalRestFlatMetric 0 0= -1 := rfl
    rw [flat,sub_neg_eq_add] at M
    have small : A/‖x‖ < (1/2:ℝ) :=
      (div_lt_iff₀ (zero_lt_two.trans r₂)).mpr (by linarith only [rA])
    linarith only [(abs_le.mp M).2,small]
  · intro v w v₀ w₀
    exact c30rTod5_native_pair_change_across_all_literal_metric_slots (F q) originalRestFlatMetric
      (A/‖x‖) v w d v₀ w₀

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_original_harmonic_retained_outer_end_pays_its_flat_metric_and_first_slots_in_one_physical_stationary_tube
