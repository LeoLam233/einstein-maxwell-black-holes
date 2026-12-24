import integration_tod3.SpinActualPeriodicSourceSolve

/-! A weak H¹ test may be integrated once against the original smooth
periodic divergence operator, by closure of the actual smooth graph.
In particular the variational H⁻¹ solution satisfies the SAME tested
equation that was extracted directly from the original L² spinor. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness Tod4
open scoped ContDiff ENNReal BigOperators Topology
noncomputable section

theorem actual_periodGradMatrix_pair_symm (A : Fin 3→Fin 3→CubePoint→ℝ)
    (hS : ∀ x i j,A i j x=A j i x) (x : CubePoint) (u v : CubeGrad) :
    inner ℝ (periodGradMatrix A x u) v=inner ℝ (periodGradMatrix A x v) u := by
  rw [periodGradMatrix_pair,periodGradMatrix_pair,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hS x j i]
  ring

theorem actual_periodic_H1_divergence_adjoint
    (T : ℝ) (hT : 0<T) (A : Fin 3→Fin 3→CubePoint→ℝ)
    (hA : ∀ i j,ContDiff ℝ ∞ (A i j)) (perA : ∀ i j k x,A i j (x+T•cubeCoordinate k)=A i j x)
    (symA : ∀ x i j,A i j x=A j i x)
    (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p) (perP : IsCubePeriodic T p)
    (u : ActualPeriodicH1 T) :
    let μ := actualCubePeriodMeasure T
    let D := actualPeriodicSmoothCore T
    (∫ x,chartDivergenceScalar A p x*stationaryGraphCompleteScalar D u x ∂μ)=
      -(∫ x,inner ℝ (periodGradMatrix A x (stationaryGraphCompleteGradient D u x))
        (writtenCubeGradient p x) ∂μ) := by
  let μ := actualCubePeriodMeasure T
  let D := actualPeriodicSmoothCore T
  let a := chartDivergenceScalar A p
  let b := fun x=>periodGradMatrix A x (writtenCubeGradient p x)
  have ca : Continuous a := by
    unfold a chartDivergenceScalar
    exact continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>
      (smooth_chartDirectional ((hA i j).mul (smooth_chartDirectional hp _)) _).continuous))
  have cb : Continuous b :=
    (periodGradMatrix_continuous A fun i j=>(hA i j).continuous).clm_apply (writtenCubeGradient_continuous p hp)
  let ma := actualCell_continuous_memLp T a ca
  let mb := actualCell_continuous_memLp T b cb
  have fa := MemLp.coeFn_toLp ma
  have fb := MemLp.coeFn_toLp mb
  have reada (v : PeriodCellScalar T) : (∫ x,inner ℝ ((ma.toLp a) x) (v x) ∂μ)=
      (∫ x,a x*v x ∂μ) := by
    apply integral_congr_ae
    filter_upwards [fa] with x hx
    rw [hx,Real.inner_apply,mul_comm]
  have readb (v : PeriodCellGradient T) : (∫ x,inner ℝ ((mb.toLp b) x) (v x) ∂μ)=
      (∫ x,inner ℝ (b x) (v x) ∂μ) :=
    integral_congr_ae (fb.mono (fun _ hx=>congrArg (fun V=>inner ℝ V _) hx))
  have core (v : PeriodCellPair T) (hv : v∈D) :
      (∫ x,inner ℝ ((ma.toLp a) x) (stationaryGraphScalarRead v x) ∂μ) +
      (∫ x,inner ℝ ((mb.toLp b) x) (stationaryGraphGradientRead v x) ∂μ)=0 := by
    obtain ⟨q,hq,perQ,_zq,rfl⟩ := hv
    rw [reada,readb,actualPeriodicSmoothCore_scalarRead,actualPeriodicSmoothCore_gradientRead]
    have eq₁ : (∫ x,a x*actualPeriodScalar T q hq x ∂μ)=(∫ x,a x*q x ∂μ) :=
      integral_congr_ae ((MemLp.coeFn_toLp (actualCell_continuous_memLp T q hq.continuous)).mono
        (fun x h=>congrArg (fun e=>a x*e) h))
    have eq₂ : (∫ x,inner ℝ (b x) (actualPeriodGradient T q hq x) ∂μ)=
        (∫ x,∑ i,∑ j,A i j x*chartDirectional (cubeCoordinate j) p x*
          chartDirectional (cubeCoordinate i) q x ∂μ) := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (actualCell_continuous_memLp T (writtenCubeGradient q)
        (writtenCubeGradient_continuous q hq))] with x hx
      rw [show (actualPeriodGradient T q hq) x=writtenCubeGradient q x from hx]
      change inner ℝ (periodGradMatrix A x (writtenCubeGradient p x)) (writtenCubeGradient q x)=_
      rw [periodGradMatrix_pair]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [writtenCubeGradient_apply,writtenCubeGradient_apply]
      ring
    rw [eq₁,eq₂]
    have H := actual_periodic_divergence_pairing T hT A hA perA p q hp hq perP perQ
    change (∫ x,a x*q x ∂μ)=_ at H
    linarith only [H]
  have H := actualStationaryGraphWeakIntegrals_pass_to_completion μ D (ma.toLp a) (mb.toLp b) core u
  rw [reada,readb] at H
  have E : (∫ x,inner ℝ (b x) (stationaryGraphCompleteGradient D u x) ∂μ)=
      (∫ x,inner ℝ (periodGradMatrix A x (stationaryGraphCompleteGradient D u x))
        (writtenCubeGradient p x) ∂μ) :=
    integral_congr_ae (ae_of_all μ (fun x=>actual_periodGradMatrix_pair_symm A symA x _ _))
  rw [E] at H
  change (∫ x,a x*stationaryGraphCompleteScalar D u x ∂μ)=_
  linarith only [H]

theorem actual_periodic_annihilator_minus_solution
    (T : ℝ) (hT : 0<T) (A : Fin 3→Fin 3→CubePoint→ℝ)
    (hA : ∀ i j,ContDiff ℝ ∞ (A i j)) (perA : ∀ i j k x,A i j (x+T•cubeCoordinate k)=A i j x)
    (symA : ∀ x i j,A i j x=A j i x)
    (κ : ℝ) (hκ : 0<κ) (ell : ∀ x v,
      κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j x) v)
    (z f : CubePoint→ℝ) (F : Fin 3→CubePoint→ℝ)
    (hf : MemLp f 2 (actualCubePeriodMeasure T)) (hF : ∀ i,MemLp (F i) 2 (actualCubePeriodMeasure T))
    (eq : ∀ p : CubePoint→ℝ,ContDiff ℝ ∞ p→
      (∫ x,chartDivergenceScalar A p x*z x ∂actualCubePeriodMeasure T)=
        (∫ x,firstOrderTestLoad f F p x ∂actualCubePeriodMeasure T)) :
    ∃ y : ActualPeriodicH1 T,∀ p : CubePoint→ℝ,∀ _hp : ContDiff ℝ ∞ p,
      IsCubePeriodic T p→(∫ x,p x ∂actualCubePeriodMeasure T)=0→
      (∫ x,chartDivergenceScalar A p x*z x ∂actualCubePeriodMeasure T)=
        ∫ x,chartDivergenceScalar A p x*
          stationaryGraphCompleteScalar (actualPeriodicSmoothCore T) y x ∂actualCubePeriodMeasure T := by
  obtain ⟨y,solve⟩ := actual_periodic_scalar_matrix_HMinusOne_solution T hT A hA κ hκ ell f F hf hF
  refine ⟨y,fun p hp perP zp=>?_⟩
  rw [eq p hp,actual_periodic_H1_divergence_adjoint T hT A hA perA symA p hp perP y]
  exact (solve p hp perP zp).symm

#print axioms actual_periodic_H1_divergence_adjoint
#print axioms actual_periodic_annihilator_minus_solution
end
end EMClassification.Tod3.SpinWeak
