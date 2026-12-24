import integration_tod3.RestActualOriginalGraphNativeADMBook

/-! Uniform old-lapse limit on the actual solved graph's original
harmonic end. The true late packet already identifies its squared lapse
as f/(1-q), with the same f and the same graph conormal correction q.
There is no new asymptotic metric, observer, height, or determinant
book. Using an arbitrary moving angle excludes nonuniform tails. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Recovery RestNewton
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

theorem the_same_actual_old_Jacobi_lapse_tends_to_one_on_every_true_moving_sphere_of_its_original_harmonic_ADM_chart
    (D : RestActualOriginalPhysicalEndReceipt H τ) {u : Q→ℝ}
    {k : OpenPartialHomeomorph Q SpaceModel} (K : RestMassActualOneGraphNativeADMBook H τ D u k)
    (n : ℝ→GraphUnitSphere) :
    Tendsto (fun r=>K.N (k.symm (restActualFarSpherePoint r (n r)))) atTop (𝓝 1) := by
  let C := (restMassActualSameOriginalWholeStationaryShear H τ D D.cutRadius le_rfl).toPhysicalChart
  let L := restMassActualWholeTubeCriticalData H τ D D.cutRadius le_rfl
  let W := K.late
  let f := restMassSameWrittenF C τ
  let g := restMassSameWrittenGamma C τ
  let w := restMassSamePhysicalGraphShift C τ W.v
  let q := restMassConormalCorrection f g w
  let x := fun r=>restActualFarSpherePoint r (n r)
  have tail (y : SpaceModel) (hy : D.cutRadius<‖y‖) :
      restTimeWrittenSlice τ y∈normActualRestPhysicalFarCoordinates D.cutRadius := by
    change D.cutRadius<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice τ y)‖
    rwa [rest_mass_actual_harmonic_slice_density_projection]
  obtain ⟨R,B,RW,_B0,E⟩ := rest_mass_one_true_graph_native_conormal_has_far_price L tail W
  have radii : ∀ᶠ r in atTop,‖x r‖=r := (eventually_ge_atTop (0:ℝ)).mono
    (fun r hr=>rest_actual_farSpherePoint_norm r hr (n r))
  have f1 : Tendsto (fun r=>f (x r)) atTop (𝓝 1) := by
    have v := (rest_mass_original_state_vanishes_on_moving_far_sphere L (.inl (0,0)) n).const_sub 1
    rw [sub_zero] at v
    exact v
  have Q0 : Tendsto (fun r=>q (x r)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have V := (tendsto_inv_atTop_zero.pow 2).const_mul B
    rw [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] at V
    refine squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ V
    filter_upwards [radii,eventually_gt_atTop R] with r hr hR
    rw [sub_zero,Real.norm_eq_abs,inv_pow,←div_eq_mul_inv]
    simpa only [hr] using (E (x r) (hr.symm ▸ hR)).2.1
  have Q1 : Tendsto (fun r=>1-q (x r)) atTop (𝓝 1) := by
    simpa only [sub_zero] using Q0.const_sub 1
  have div : Tendsto (fun r=>f (x r)/(1-q (x r))) atTop (𝓝 1) := by
    have point : ((fun r : ℝ=>f (x r)) / fun r=>1-q (x r))=(fun r=>f (x r)/(1-q (x r))) := by
      funext r
      exact Pi.div_apply _ _ r
    have V := f1.div Q1 one_ne_zero
    rw [point,div_one] at V
    exact V
  have square : Tendsto (fun r=>(K.N (k.symm (x r)))^2) atTop (𝓝 1) := by
    apply div.congr'
    filter_upwards [radii,eventually_gt_atTop W.R] with r hr rw
    have hx : W.R<‖x r‖ := hr.symm ▸ rw
    have hz : K.N (k.symm (x r))=W.N (x r) := by
      simpa only [Function.comp_apply,K.chartEq] using K.sameLapse hx
    rw [hz]
    exact (W.sameLapse (x r) hx).symm
  have root : Tendsto (fun r=>Real.sqrt ((K.N (k.symm (x r)))^2)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Real.sqrt_one] using Real.continuous_sqrt.continuousAt.tendsto.comp square
  exact root.congr (fun r=>Real.sqrt_sq (K.Npositive (k.symm (x r))).le)

theorem the_same_old_physical_ADM_Jacobi_lapse_has_its_uniform_unit_trace_on_the_whole_untrimmed_harmonic_tail
    (D : RestActualOriginalPhysicalEndReceipt H τ) {u : Q→ℝ}
    {k : OpenPartialHomeomorph Q SpaceModel} (K : RestMassActualOneGraphNativeADMBook H τ D u k) :
    ∀ δ:ℝ,0<δ→ ∃ R:ℝ,1≤R ∧
      ∀y:SpaceModel,R<‖y‖→ |K.N (k.symm y)-1|<δ := by
  intro δ dp
  letI : Nonempty GraphUnitSphere := ⟨⟨endUnitAxis 0,by
    apply Metric.mem_sphere.mpr
    rw [dist_zero_right,norm_original_end_axis_unit]⟩⟩
  have near :=
    rest_actual_uniform_limit_from_all_moving_indices
      (fun r z=>K.N (k.symm (restActualFarSpherePoint r z))) 1
      (the_same_actual_old_Jacobi_lapse_tends_to_one_on_every_true_moving_sphere_of_its_original_harmonic_ADM_chart D K)
      δ dp
  obtain ⟨R,hR⟩ := eventually_atTop.1 near
  refine ⟨max R 1,le_max_right _ _,?_⟩
  intro y hy
  let t := ‖y‖
  have tp : 0<t := zero_lt_one.trans ((le_max_right R 1).trans_lt hy)
  let z : GraphUnitSphere := ⟨t⁻¹ • y,by
    apply Metric.mem_sphere.mpr
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr tp),inv_mul_cancel₀ tp.ne']⟩
  have ray : restActualFarSpherePoint t z=y := by
    change t • (t⁻¹ • y)=y
    rw [smul_smul,mul_inv_cancel₀ tp.ne',one_smul]
  simpa only [ray] using hR t ((le_max_left R 1).trans hy.le) z

#print axioms the_same_actual_old_Jacobi_lapse_tends_to_one_on_every_true_moving_sphere_of_its_original_harmonic_ADM_chart
#print axioms the_same_old_physical_ADM_Jacobi_lapse_has_its_uniform_unit_trace_on_the_whole_untrimmed_harmonic_tail
end
end EMClassification.Tod3.RestHarmonic
