import integration_tod3.SpinActualPeriodCellPoincare
import integration_tod3.SpinActualPeriodicCell

/-! True three-axis integration by parts on the same period cell.
Each underlying one-dimensional FTC measures the difference between
the two periodic face reads; there is no assumed boundary vanishing. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness
open scoped ContDiff ENNReal BigOperators
noncomputable section

abbrev intervalPeriodMeasure (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

theorem actual_periodCell_measure_prod (T : ℝ) :
    actualCubePeriodMeasure T=((intervalPeriodMeasure T).prod (intervalPeriodMeasure T)).prod
      (intervalPeriodMeasure T) := by
  unfold actualCubePeriodMeasure cubeCell cubeLebesgue intervalPeriodMeasure
  simp only [zero_add]
  rw [Measure.prod_restrict,Measure.prod_restrict]

theorem continuous_actual_periodCell_integrable (T : ℝ) (u : CubePoint→ℝ)
    (hu : Continuous u) : Integrable u (actualCubePeriodMeasure T) := by
  let _ : IsFiniteMeasure (actualCubePeriodMeasure T) := actualCellMeasure_finite T
  exact (actualCell_continuous_memLp T u hu).integrable (by norm_num)

theorem continuous_actual_periodFace_integrable (T : ℝ) (u : ℝ×ℝ→ℝ)
    (hu : Continuous u) :
    Integrable u ((intervalPeriodMeasure T).prod (intervalPeriodMeasure T)) := by
  let μ := intervalPeriodMeasure T
  have hfin : IsFiniteMeasure μ := by
    constructor
    simp [μ,intervalPeriodMeasure,Measure.restrict_apply,Real.volume_Ioc]
  let _ := hfin
  have b : ∀ᵐ x ∂μ.prod μ, x∈Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T := by
    change ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ioc 0 T)).prod
        ((volume : Measure ℝ).restrict (Ioc 0 T)), x∈Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (μ:=(volume : Measure ℝ).prod volume)
      (measurableSet_Ioc.prod measurableSet_Ioc)).mono (fun _ hx=>
        ⟨Ioc_subset_Icc_self hx.1,Ioc_subset_Icc_self hx.2⟩)
  exact actual_integrable_near_compactSupport _ (isCompact_Icc.prod isCompact_Icc) b u hu

theorem actual_periodic_interval_derivative_integral (T : ℝ) (hT : 0<T) (p d : ℝ→ℝ)
    (hd : Continuous d) (D : ∀ x,HasDerivAt p (d x) x) (hp : p T=p 0) :
    (∫ x,d x ∂intervalPeriodMeasure T)=0 := by
  change (∫ x in Ioc 0 T,d x)=0
  rw [←intervalIntegral.integral_of_le hT.le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>D x) (hd.intervalIntegrable 0 T),hp,sub_self]

theorem actual_periodic_axis_derivative_integral
    (T : ℝ) (hT : 0<T) (f : CubePoint→ℝ) (hf : ContDiff ℝ ∞ f)
    (per : ∀ i : Fin 3, ∀ x,f (x+T•cubeCoordinate i)=f x) (i : Fin 3) :
    (∫ x,chartDirectional (cubeCoordinate i) f x ∂actualCubePeriodMeasure T)=0 := by
  let μ := intervalPeriodMeasure T
  let d (i : Fin 3) := chartDirectional (cubeCoordinate i) f
  have C (i : Fin 3) : Continuous (d i) := (smooth_chartDirectional hf _).continuous
  have I (i : Fin 3) : Integrable (d i) ((μ.prod μ).prod μ) := by
    rw [←actual_periodCell_measure_prod T]
    exact continuous_actual_periodCell_integrable T (d i) (C i)
  have dx (y z : ℝ) : (∫ t,d 0 ((t,y),z) ∂μ)=0 := by
    apply actual_periodic_interval_derivative_integral T hT (fun t=>f ((t,y),z))
    · exact (C 0).comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    · intro x
      simpa [d,cubeCoordinate,cubeDirectionX,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
        actual_cube_lineDeriv f (hf.differentiable (by simp)) ((0,y),z) cubeDirectionX x
    · simpa [cubeCoordinate,cubeDirectionX,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using per 0 ((0,y),z)
  have dy (x z : ℝ) : (∫ t,d 1 ((x,t),z) ∂μ)=0 := by
    apply actual_periodic_interval_derivative_integral T hT (fun t=>f ((x,t),z))
    · exact (C 1).comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    · intro y
      simpa [d,cubeCoordinate,cubeDirectionY,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
        actual_cube_lineDeriv f (hf.differentiable (by simp)) ((x,0),z) cubeDirectionY y
    · simpa [cubeCoordinate,cubeDirectionY,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using per 1 ((x,0),z)
  have dz (x y : ℝ) : (∫ t,d 2 ((x,y),t) ∂μ)=0 := by
    apply actual_periodic_interval_derivative_integral T hT (fun t=>f ((x,y),t))
    · exact (C 2).comp (continuous_const.prodMk continuous_id)
    · intro z
      simpa [d,cubeCoordinate,cubeDirectionZ,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
        actual_cube_lineDeriv f (hf.differentiable (by simp)) ((x,y),0) cubeDirectionZ z
    · simpa [cubeCoordinate,cubeDirectionZ,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using per 2 ((x,y),0)
  change (∫ x,d i x ∂actualCubePeriodMeasure T)=0
  rw [actual_periodCell_measure_prod T]
  fin_cases i
  · change (∫ x,d 0 x ∂(μ.prod μ).prod μ)=0
    rw [integral_prod_symm _ (I 0)]
    have V (z : ℝ) : (∫ y : ℝ×ℝ,d 0 (y,z) ∂μ.prod μ)=0 := by
      rw [integral_prod_symm (fun y : ℝ×ℝ=>d 0 (y,z)) (continuous_actual_periodFace_integrable T _ 
        ((C 0).comp (continuous_id.prodMk continuous_const)))]
      change (∫ y,∫ t,d 0 ((t,y),z) ∂μ ∂μ)=0
      simp_rw [dx]
      exact integral_zero _ _
    simp_rw [V]
    exact integral_zero _ _
  · change (∫ x,d 1 x ∂(μ.prod μ).prod μ)=0
    rw [integral_prod_symm _ (I 1)]
    have V (z : ℝ) : (∫ y : ℝ×ℝ,d 1 (y,z) ∂μ.prod μ)=0 := by
      rw [integral_prod (fun y : ℝ×ℝ=>d 1 (y,z)) (continuous_actual_periodFace_integrable T _
        ((C 1).comp (continuous_id.prodMk continuous_const)))]
      change (∫ x,∫ t,d 1 ((x,t),z) ∂μ ∂μ)=0
      simp_rw [dy]
      exact integral_zero _ _
    simp_rw [V]
    exact integral_zero _ _
  · change (∫ x,d 2 x ∂(μ.prod μ).prod μ)=0
    rw [integral_prod _ (I 2)]
    have V (y : ℝ×ℝ) : (∫ t,d 2 (y,t) ∂μ)=0 := dz y.1 y.2
    simp_rw [V]
    exact integral_zero _ _

theorem writtenCubeDirectional_mul (p q : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) (i : Fin 3) (x : CubePoint) :
    chartDirectional (cubeCoordinate i) (fun y=>p y*q y) x =
      chartDirectional (cubeCoordinate i) p x*q x+p x*chartDirectional (cubeCoordinate i) q x := by
  unfold chartDirectional
  change fderiv ℝ (p*q) x (cubeCoordinate i)=_
  rw [fderiv_mul (hp.differentiable (by simp) x) (hq.differentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem actual_periodCell_axis_byParts (T : ℝ) (hT : 0<T)
    (p q : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (perP : ∀ i : Fin 3, ∀ x,p (x+T•cubeCoordinate i)=p x)
    (perQ : ∀ i : Fin 3, ∀ x,q (x+T•cubeCoordinate i)=q x) (i : Fin 3) :
    (∫ x,chartDirectional (cubeCoordinate i) p x*q x ∂actualCubePeriodMeasure T) =
      -(∫ x,p x*chartDirectional (cubeCoordinate i) q x ∂actualCubePeriodMeasure T) := by
  have V := actual_periodic_axis_derivative_integral T hT (fun x=>p x*q x)
    (hp.mul hq) (fun j x=>congrArg₂ (·*·) (perP j x) (perQ j x)) i
  simp_rw [writtenCubeDirectional_mul p q hp hq i] at V
  have Ia := integral_add
    (continuous_actual_periodCell_integrable T (fun x=>chartDirectional (cubeCoordinate i) p x*q x)
      ((smooth_chartDirectional hp _).continuous.mul hq.continuous))
    (continuous_actual_periodCell_integrable T (fun x=>p x*chartDirectional (cubeCoordinate i) q x)
      (hp.continuous.mul (smooth_chartDirectional hq _).continuous))
  have Z := Ia.symm.trans V
  linarith only [Z]

#print axioms actual_periodic_axis_derivative_integral
#print axioms actual_periodCell_axis_byParts
end
end EMClassification.Tod3.SpinWeak
