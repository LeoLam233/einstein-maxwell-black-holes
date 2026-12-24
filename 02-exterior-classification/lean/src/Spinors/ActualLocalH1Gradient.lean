import integration_tod3.SpinActualCellCompactByParts
import integration_tod3.SpinActualPeriodicH1Adjoint
import integration_tod3.SpinActualFourierConstants

/-! Local Sobolev reading of the actual periodic graph. An interior
compact test is allowed, even though it is not periodic as a global
function. The graph gradient is the original coordinate weak
derivative tested on the genuine local chart and Lebesgue measure. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness Tod4 TopologicalSpace
open scoped ContDiff ENNReal BigOperators Topology
noncomputable section

theorem actual_cell_completed_gradient_test
    (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p)
    (supp : support p⊆actualOpenUnitCube) (i : Fin 3) (u : ActualPeriodicH1 1) :
    let D := actualPeriodicSmoothCore 1
    let μ := actualCubePeriodMeasure 1
    (∫ x,p x*(stationaryGraphCompleteGradient D u x i) ∂μ)=
      -(∫ x,chartDirectional (cubeCoordinate i) p x*stationaryGraphCompleteScalar D u x ∂μ) := by
  let μ := actualCubePeriodMeasure 1
  let D := actualPeriodicSmoothCore 1
  let a := chartDirectional (cubeCoordinate i) p
  let b := fun x=>p x•periodGradBasis i
  have aC : Continuous a := (smooth_chartDirectional hp _).continuous
  have bC : Continuous b := hp.continuous.smul continuous_const
  let ma := actualCell_continuous_memLp 1 a aC
  let mb := actualCell_continuous_memLp 1 b bC
  have fa := MemLp.coeFn_toLp ma
  have fb := MemLp.coeFn_toLp mb
  have readA (f : PeriodCellScalar 1) : (∫ x,inner ℝ ((ma.toLp a) x) (f x) ∂μ)=∫ x,a x*f x ∂μ := by
    apply integral_congr_ae
    filter_upwards [fa] with x hx
    rw [hx,Real.inner_apply,mul_comm]
  have readB (g : PeriodCellGradient 1) : (∫ x,inner ℝ ((mb.toLp b) x) (g x) ∂μ)=∫ x,p x*g x i ∂μ := by
    apply integral_congr_ae
    filter_upwards [fb] with x hx
    rw [hx]
    change inner ℝ (p x•periodGradBasis i) (g x)=_
    rw [real_inner_smul_left,inner_periodGradBasis i]
  have K (v : PeriodCellPair 1) (hv : v∈D) :
      (∫ x,inner ℝ ((ma.toLp a) x) (stationaryGraphScalarRead v x) ∂μ)+
        (∫ x,inner ℝ ((mb.toLp b) x) (stationaryGraphGradientRead v x) ∂μ)=0 := by
    obtain ⟨q,hq,_s,_z,rfl⟩ := hv
    rw [readA,readB,actualPeriodicSmoothCore_scalarRead,actualPeriodicSmoothCore_gradientRead]
    have Aread : (∫ x,a x*actualPeriodScalar 1 q hq x ∂μ)=(∫ x,q x*a x ∂μ) :=
      integral_congr_ae ((MemLp.coeFn_toLp (actualCell_continuous_memLp 1 q hq.continuous)).mono
        (fun x e=>by change a x*actualPeriodScalar 1 q hq x=q x*a x; rw [show actualPeriodScalar 1 q hq x=q x from e,mul_comm]))
    have Bread : (∫ x,p x*(actualPeriodGradient 1 q hq x i) ∂μ)=
        (∫ x,chartDirectional (cubeCoordinate i) q x*p x ∂μ) :=
      integral_congr_ae ((MemLp.coeFn_toLp (actualCell_continuous_memLp 1 _
        (writtenCubeGradient_continuous q hq))).mono (fun x e=>by
          change p x*(actualPeriodGradient 1 q hq x i)=_
          rw [show actualPeriodGradient 1 q hq x=writtenCubeGradient q x from e,
            writtenCubeGradient_apply,mul_comm]))
    rw [Aread,Bread]
    linarith only [actual_unitCube_local_byParts q p hq hp supp i]
  have J := actualStationaryGraphWeakIntegrals_pass_to_completion μ D (ma.toLp a) (mb.toLp b) K u
  rw [readA,readB] at J
  change (∫ x,p x*stationaryGraphCompleteGradient D u x i ∂μ)=-(∫ x,a x*stationaryGraphCompleteScalar D u x ∂μ)
  linarith only [J]

theorem actual_local_gradient_inner_load (T : ℝ) (p : CubePoint→ℝ)
    (hp : MemLp p 2 (actualCubePeriodMeasure T)) (v : PeriodCellScalar T) :
    inner ℝ (hp.toLp p) v=∫ x,p x*v x ∂actualCubePeriodMeasure T := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hp] with x hx
  rw [hx,Real.inner_apply,mul_comm]

theorem actual_unitCube_H1_weak_gradient
    {U : Opens CubePoint} (UQ : (U : Set CubePoint)⊆actualOpenUnitCube)
    (z : CubePoint→ℝ) (hz : MemLp z 2 (actualCubePeriodMeasure 1))
    (u : ActualPeriodicH1 1) (c : ℝ)
    (same : z =ᵐ[actualCubePeriodMeasure 1] fun x=>stationaryGraphCompleteScalar (actualPeriodicSmoothCore 1) u x+c)
    (i : Fin 3) :
    let G := fun x=>stationaryGraphCompleteGradient (actualPeriodicSmoothCore 1) u x i
    MemLp G 2 (cubeLebesgue.restrict U) ∧ TestedWeakDerivative cubeLebesgue U (cubeCoordinate i) z G := by
  let μ := actualCubePeriodMeasure 1
  let D := actualPeriodicSmoothCore 1
  let g := stationaryGraphCompleteGradient D u
  let v := stationaryGraphCompleteScalar D u
  let G := fun x=>g x i
  have gL : MemLp G 2 μ := by
    simpa only [G,innerSL_apply_apply,inner_periodGradBasis] using
      (Lp.memLp g).continuousLinearMap_comp (innerSL ℝ (periodGradBasis i))
  have UQ' : (U : Set CubePoint)⊆cubeCell 0 0 0 1 := UQ.trans actualOpenUnitCube_in_cell
  refine ⟨gL.mono_measure (Measure.restrict_mono UQ' le_rfl),fun p hp=>?_⟩
  let a := chartDirectional (cubeCoordinate i) p
  have pS : support p⊆actualOpenUnitCube := (subset_tsupport p).trans (hp.2.2.trans UQ)
  have J := actual_cell_completed_gradient_test p hp.1 pS i u
  have S₀ : support (fun x=>p x*G x)⊆cubeCell 0 0 0 1 := by
    intro x hx
    have hh : p x≠0 := by intro E; exact hx (by change p x*G x=0; rw [E,zero_mul])
    exact UQ' (hp.2.2 (subset_tsupport p hh))
  have S₁ : support (fun x=>a x*z x)⊆cubeCell 0 0 0 1 := by
    intro x hx
    have hh : a x≠0 := by intro E; exact hx (by change a x*z x=0; rw [E,zero_mul])
    exact UQ' ((hp.directional (cubeCoordinate i)).2.2 (subset_tsupport a hh))
  have mA := actualCell_continuous_memLp 1 a (smooth_chartDirectional hp.1 _).continuous
  have w : hz.toLp z=v+c•unitPeriodCellOne := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp hz,same,Lp.coeFn_add v (c•unitPeriodCellOne),
      Lp.coeFn_smul c unitPeriodCellOne,unitPeriodCellOne_ae] with x zR hx ha hs h₁
    rw [zR,hx]
    change v x+c=(v+c•unitPeriodCellOne) x
    rw [ha]
    change _=v x+(c•unitPeriodCellOne) x
    rw [hs]
    change _=v x+c*unitPeriodCellOne x
    rw [h₁,mul_one]
  have E : (∫ x,a x*z x ∂μ)=∫ x,a x*v x ∂μ := by
    have R : (∫ x,a x*z x ∂μ)=∫ x,a x*(hz.toLp z x) ∂μ :=
      integral_congr_ae ((MemLp.coeFn_toLp hz).mono (fun x q=>congrArg (a x*·) q.symm))
    have F : inner ℝ (mA.toLp a) unitPeriodCellOne=0 := by
      rw [real_inner_comm]
      have E' := (actual_periodScalar_pair 1 unitPeriodCellOne a (smooth_chartDirectional hp.1 _)).symm
      change inner ℝ unitPeriodCellOne (mA.toLp a)=(∫ x,unitPeriodCellOne x*a x ∂μ) at E'
      rw [E',integral_congr_ae (unitPeriodCellOne_ae.mono (fun x h=>by
        rw [h,one_mul]))]
      obtain ⟨X,Y,Z⟩ := actual_unit_cube_no_face_trace p pS
      exact actual_cell_axis_derivative_integral_faces 1 one_pos p hp.1
        ⟨fun y z=>(X y z).1.trans (X y z).2.symm,fun x z=>(Y x z).1.trans (Y x z).2.symm,
          fun x y=>(Z x y).1.trans (Z x y).2.symm⟩ i
    rw [R,←actual_local_gradient_inner_load 1 a mA _,←actual_local_gradient_inner_load 1 a mA v,
      w,inner_add_right,real_inner_smul_right,F,mul_zero,add_zero]
  change (∫ x,p x*G x ∂cubeLebesgue)=-(∫ x,a x*z x ∂cubeLebesgue)
  rw [←integral_restrict_of_actual_support S₀,←integral_restrict_of_actual_support S₁]
  change (∫ x,p x*G x ∂μ)=-(∫ x,a x*z x ∂μ)
  exact J.trans (congrArg Neg.neg E.symm)

#print axioms actual_cell_completed_gradient_test
#print axioms actual_unitCube_H1_weak_gradient
end
end EMClassification.Tod3.SpinWeak
