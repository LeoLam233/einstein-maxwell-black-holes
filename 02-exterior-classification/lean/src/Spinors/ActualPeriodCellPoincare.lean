import integration_tod3.SpinActualCubePoincare
import integration_tod3.SpinActualWeakSmooth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space

/-! The actual period-cell scalar/gradient Hilbert norms and the
literal mean-zero Poincaré inequality. It is obtained from the
previous full-cube FTC estimate on the SAME product Lebesgue cell,
not imposed as an additional hypothesis for the torus inversion. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness
open scoped ContDiff ENNReal BigOperators
noncomputable section

def actualCubePeriodMeasure (T : ℝ) : Measure CubePoint :=
  cubeLebesgue.restrict (cubeCell 0 0 0 T)

abbrev CubeGrad := EuclideanSpace ℝ (Fin 3)

def writtenCubeGradient (f : CubePoint→ℝ) (x : CubePoint) : CubeGrad :=
  WithLp.toLp 2 (fun i=>chartDirectional (cubeCoordinate i) f x)

theorem writtenCubeGradient_apply (f : CubePoint→ℝ) (x : CubePoint) (i : Fin 3) :
    writtenCubeGradient f x i=chartDirectional (cubeCoordinate i) f x := rfl

theorem writtenCubeGradient_continuous (f : CubePoint→ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (writtenCubeGradient f) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3=>ℝ)).comp
    (continuous_pi (fun i=>(smooth_chartDirectional hf (cubeCoordinate i)).continuous))

theorem actualCellMeasure_finite (T : ℝ) : IsFiniteMeasure (actualCubePeriodMeasure T) := by
  let K := (Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T) ×ˢ Icc (0:ℝ) T
  have Kc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have sub : cubeCell 0 0 0 T⊆K := by
    intro x hx
    exact ⟨⟨Ioc_subset_Icc_self (by simpa only [zero_add] using hx.1.1),
      Ioc_subset_Icc_self (by simpa only [zero_add] using hx.1.2)⟩,
      Ioc_subset_Icc_self (by simpa only [zero_add] using hx.2)⟩
  refine ⟨?_⟩
  unfold actualCubePeriodMeasure
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact (measure_mono sub).trans_lt Kc.measure_lt_top

theorem actualCell_continuous_memLp {F : Type*} [NormedAddCommGroup F]
    (T : ℝ) (f : CubePoint→F) (cf : Continuous f) :
    MemLp f 2 (actualCubePeriodMeasure T) := by
  let _ : IsFiniteMeasure (actualCubePeriodMeasure T) := actualCellMeasure_finite T
  let K := (Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T) ×ˢ Icc (0:ℝ) T
  have Kc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨C,hC⟩ := (Kc.image cf.norm).bddAbove
  have qM : MeasurableSet (cubeCell 0 0 0 T) := (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc
  refine MemLp.of_bound cf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (μ:=cubeLebesgue) qM] with x hx
  exact hC ⟨x,⟨⟨Ioc_subset_Icc_self (by simpa only [zero_add] using hx.1.1),
    Ioc_subset_Icc_self (by simpa only [zero_add] using hx.1.2)⟩,
    Ioc_subset_Icc_self (by simpa only [zero_add] using hx.2)⟩,rfl⟩

theorem actual_Lp_norm_sq_integral {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure X}
    {p : X→F} (h : MemLp p 2 μ) : ‖h.toLp p‖^2=∫ x,‖p x‖^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp h] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

theorem writtenCubeGradient_l2_density (f : CubePoint→ℝ) (x : CubePoint) :
    ‖writtenCubeGradient f x‖^2 =
      (chartDirectional cubeDirectionX f x)^2+
      (chartDirectional cubeDirectionY f x)^2+
      (chartDirectional cubeDirectionZ f x)^2 := by
  simpa [Fin.sum_univ_succ,writtenCubeGradient_apply,cubeCoordinate,add_assoc] using
    EuclideanSpace.real_norm_sq_eq (writtenCubeGradient f x)

set_option maxHeartbeats 1700000 in
theorem actual_periodCell_meanZero_Poincare_norm
    (T : ℝ) (hT : 0<T) (f : CubePoint→ℝ) (hf : ContDiff ℝ ∞ f)
    (hf₀ : (∫ x,f x ∂actualCubePeriodMeasure T)=0) :
    let g := writtenCubeGradient f
    ‖(actualCell_continuous_memLp T f hf.continuous).toLp f‖^2 ≤
      (3/2)*T^2*‖(actualCell_continuous_memLp T g (writtenCubeGradient_continuous f hf)).toLp g‖^2 := by
  let g := writtenCubeGradient f
  let D := fun v=>chartDirectional v f
  have c (v : CubePoint) : Continuous (D v) := (smooth_chartDirectional hf v).continuous
  have d₁ (x y z : ℝ) : HasDerivAt (fun t=>f ((t,y),z)) (D cubeDirectionX ((x,y),z)) x := by
    simpa [D,cubeDirectionX,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
      actual_cube_lineDeriv f (hf.differentiable (by simp)) ((0,y),z) cubeDirectionX x
  have d₂ (x y z : ℝ) : HasDerivAt (fun t=>f ((x,t),z)) (D cubeDirectionY ((x,y),z)) y := by
    simpa [D,cubeDirectionY,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
      actual_cube_lineDeriv f (hf.differentiable (by simp)) ((x,0),z) cubeDirectionY y
  have d₃ (x y z : ℝ) : HasDerivAt (fun t=>f ((x,y),t)) (D cubeDirectionZ ((x,y),z)) z := by
    simpa [D,cubeDirectionZ,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using
      actual_cube_lineDeriv f (hf.differentiable (by simp)) ((x,y),0) cubeDirectionZ z
  have W := actual_cube_lebesgue_poincare 0 0 0 T hT
    (fun x y z=>f ((x,y),z)) (fun x y z=>D cubeDirectionX ((x,y),z))
    (fun x y z=>D cubeDirectionY ((x,y),z)) (fun x y z=>D cubeDirectionZ ((x,y),z))
    hf.continuous (c cubeDirectionX) (c cubeDirectionY) (c cubeDirectionZ) d₁ d₂ d₃
  change (∫ x,(f x-T⁻¹^3*(∫ y,f y ∂actualCubePeriodMeasure T))^2 ∂actualCubePeriodMeasure T) ≤
    (3/2)*T^2*((∫ x,(D cubeDirectionX x)^2 ∂actualCubePeriodMeasure T)+
      (∫ x,(D cubeDirectionY x)^2 ∂actualCubePeriodMeasure T)+
      (∫ x,(D cubeDirectionZ x)^2 ∂actualCubePeriodMeasure T)) at W
  rw [hf₀,mul_zero] at W
  simp only [sub_zero] at W
  have I (v : CubePoint) : Integrable (fun x=>(D v x)^2) (actualCubePeriodMeasure T) :=
    (memLp_two_iff_integrable_sq (c v).aestronglyMeasurable).mp (actualCell_continuous_memLp T (D v) (c v))
  have E : (∫ x,‖g x‖^2 ∂actualCubePeriodMeasure T)=
      (∫ x,(D cubeDirectionX x)^2 ∂actualCubePeriodMeasure T)+
        (∫ x,(D cubeDirectionY x)^2 ∂actualCubePeriodMeasure T)+
        (∫ x,(D cubeDirectionZ x)^2 ∂actualCubePeriodMeasure T) := by
    change (∫ x,‖writtenCubeGradient f x‖^2 ∂actualCubePeriodMeasure T)=_
    simp_rw [writtenCubeGradient_l2_density]
    change (∫ x,((fun y=>(D cubeDirectionX y)^2)+(fun y=>(D cubeDirectionY y)^2)) x+
      (D cubeDirectionZ x)^2 ∂actualCubePeriodMeasure T)=_
    calc
      _ = (∫ x,((fun y=>(D cubeDirectionX y)^2)+(fun y=>(D cubeDirectionY y)^2)) x
          ∂actualCubePeriodMeasure T)+(∫ x,(D cubeDirectionZ x)^2 ∂actualCubePeriodMeasure T) :=
        integral_add ((I cubeDirectionX).add (I cubeDirectionY)) (I cubeDirectionZ)
      _ = _ := congrArg (fun val : ℝ=>val+(∫ x,(D cubeDirectionZ x)^2 ∂actualCubePeriodMeasure T))
        (integral_add (I cubeDirectionX) (I cubeDirectionY))
  dsimp only
  rw [actual_Lp_norm_sq_integral,actual_Lp_norm_sq_integral,E]
  simpa only [Real.norm_eq_abs,sq_abs] using W

#print axioms actualCell_continuous_memLp
#print axioms actual_periodCell_meanZero_Poincare_norm
end
end EMClassification.Tod3.SpinWeak
