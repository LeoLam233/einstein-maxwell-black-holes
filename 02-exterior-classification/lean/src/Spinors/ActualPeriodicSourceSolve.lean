import integration_tod3.SpinActualPeriodicHMinusOneInverse
import integration_tod3.SpinActualPeriodicMatrixHilbert
import integration_tod3.SpinActualPeriodicSmoothOperators

/-! Solve using the same literal scalar plus divergence load that was
extracted from the weighted physical annihilator. The tests and both
contractions are the actual periodic chart scalar/gradient reads. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness Tod4
open scoped ContDiff ENNReal BigOperators Topology
noncomputable section

def actualPeriodicSmoothLift (T : ℝ) (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p)
    (sp : IsCubePeriodic T p) (zp : (∫ x,p x ∂actualCubePeriodMeasure T)=0) :
    ActualPeriodicH1 T :=
  ⟨actualPeriodPair T p hp,Submodule.le_topologicalClosure _ ⟨p,hp,sp,zp,rfl⟩⟩

theorem actualPeriodicSmoothLift_scalar_ae (T : ℝ) (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p)
    (sp : IsCubePeriodic T p) (zp : (∫ x,p x ∂actualCubePeriodMeasure T)=0) :
    stationaryGraphCompleteScalar (actualPeriodicSmoothCore T) (actualPeriodicSmoothLift T p hp sp zp)
      =ᵐ[actualCubePeriodMeasure T] p :=
  MemLp.coeFn_toLp (actualCell_continuous_memLp T p hp.continuous)

theorem actualPeriodicSmoothLift_gradient_ae (T : ℝ) (p : CubePoint→ℝ) (hp : ContDiff ℝ ∞ p)
    (sp : IsCubePeriodic T p) (zp : (∫ x,p x ∂actualCubePeriodMeasure T)=0) :
    stationaryGraphCompleteGradient (actualPeriodicSmoothCore T) (actualPeriodicSmoothLift T p hp sp zp)
      =ᵐ[actualCubePeriodMeasure T] writtenCubeGradient p :=
  MemLp.coeFn_toLp (actualCell_continuous_memLp T _ (writtenCubeGradient_continuous p hp))

theorem actual_periodic_firstOrderLoad_split (T : ℝ) (f p : CubePoint→ℝ)
    (F : Fin 3→CubePoint→ℝ) (hf : MemLp f 2 (actualCubePeriodMeasure T))
    (hF : MemLp (periodGradSource F) 2 (actualCubePeriodMeasure T))
    (hp : ContDiff ℝ ∞ p) :
    (∫ x,firstOrderTestLoad f F p x ∂actualCubePeriodMeasure T)= 
      (∫ x,inner ℝ (f x) (p x) ∂actualCubePeriodMeasure T) +
      (∫ x,inner ℝ (periodGradSource F x) (writtenCubeGradient p x) ∂actualCubePeriodMeasure T) := by
  let μ := actualCubePeriodMeasure T
  have C := actualCell_continuous_memLp T p hp.continuous
  have G := actualCell_continuous_memLp T (writtenCubeGradient p) (writtenCubeGradient_continuous p hp)
  have r : (fun x=>firstOrderTestLoad f F p x) =
      fun x=>inner ℝ (f x) (p x)+inner ℝ (periodGradSource F x) (writtenCubeGradient p x) := by
    funext x
    unfold firstOrderTestLoad
    rw [periodGradSource_pair,Real.inner_apply]
    rw [mul_comm (p x)]
    congr 1
    exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
  rw [r]
  have h₁ := MeasureTheory.L2.integrable_inner (𝕜:=ℝ) (hf.toLp f) (C.toLp p)
  have h₂ := MeasureTheory.L2.integrable_inner (𝕜:=ℝ) (hF.toLp (periodGradSource F))
    (G.toLp (writtenCubeGradient p))
  exact integral_add (h₁.congr ((MemLp.coeFn_toLp hf).mp
    ((MemLp.coeFn_toLp C).mono (fun _ hx hy=>congrArg₂ (inner ℝ) hy hx))))
    (h₂.congr ((MemLp.coeFn_toLp hF).mp
      ((MemLp.coeFn_toLp G).mono (fun _ hx hy=>congrArg₂ (inner ℝ) hy hx))))

theorem actual_periodic_scalar_matrix_HMinusOne_solution
    (T : ℝ) (hT : 0<T) (A : Fin 3→Fin 3→CubePoint→ℝ)
    (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (κ : ℝ) (hκ : 0<κ) (ell : ∀ x v,
      κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j x) v)
    (f : CubePoint→ℝ) (F : Fin 3→CubePoint→ℝ)
    (hf : MemLp f 2 (actualCubePeriodMeasure T))
    (hF : ∀ i,MemLp (F i) 2 (actualCubePeriodMeasure T)) :
    let μ := actualCubePeriodMeasure T
    let D := actualPeriodicSmoothCore T
    ∃ y : ActualPeriodicH1 T,
      ∀ p : CubePoint→ℝ, ∀ _hp : ContDiff ℝ ∞ p,
        IsCubePeriodic T p→(∫ x,p x ∂μ)=0→
          -(∫ x,inner ℝ (periodGradMatrix A x (stationaryGraphCompleteGradient D y x))
            (writtenCubeGradient p x) ∂μ)=(∫ x,firstOrderTestLoad f F p x ∂μ) := by
  let μ := actualCubePeriodMeasure T
  let D := actualPeriodicSmoothCore T
  let G := periodGradSource F
  have mG := periodGradSource_memLp T F hF
  have cont := fun i j=>(hA i j).continuous
  obtain ⟨C,C₀,hC⟩ := periodGradMatrix_bound T A cont
  have ell' : ∀ᵐ x ∂μ,∀ v : CubeGrad,κ*‖v‖^2≤ inner ℝ (periodGradMatrix A x v) v :=
    ae_of_all μ (fun x v=>periodGradMatrix_energy A x κ (ell x) v)
  obtain ⟨y,hy,_⟩ := actual_periodic_HMinusOne_inverse T hT _ 
    (periodGradMatrix_continuous A cont).aestronglyMeasurable C κ C₀ hκ hC ell'
    (hf.toLp f) (mG.toLp G)
  refine ⟨y,fun p hp sp zp=>?_⟩
  let v := actualPeriodicSmoothLift T p hp sp zp
  have dv := actualPeriodicSmoothLift_gradient_ae T p hp sp zp
  have lv := actualPeriodicSmoothLift_scalar_ae T p hp sp zp
  have E₁ : (∫ x,inner ℝ (periodGradMatrix A x (stationaryGraphCompleteGradient D y x))
      (writtenCubeGradient p x) ∂μ)=
      (∫ x,inner ℝ (periodGradMatrix A x (stationaryGraphCompleteGradient D y x))
        (stationaryGraphCompleteGradient D v x) ∂μ) :=
    integral_congr_ae (dv.mono fun _ hx=>congrArg (inner ℝ _) hx.symm)
  have E₂ : (∫ x,inner ℝ ((hf.toLp f) x) (stationaryGraphCompleteScalar D v x) ∂μ)=
      (∫ x,inner ℝ (f x) (p x) ∂μ) :=
    integral_congr_ae ((MemLp.coeFn_toLp hf).mp (lv.mono (fun _ l r=>congrArg₂ (inner ℝ) r l)))
  have E₃ : (∫ x,inner ℝ ((mG.toLp G) x) (stationaryGraphCompleteGradient D v x) ∂μ)=
      (∫ x,inner ℝ (G x) (writtenCubeGradient p x) ∂μ) :=
    integral_congr_ae ((MemLp.coeFn_toLp mG).mp (dv.mono (fun _ l r=>congrArg₂ (inner ℝ) r l)))
  rw [E₁,hy.1 v,E₂,E₃,neg_neg,actual_periodic_firstOrderLoad_split T f p F hf mG hp]

#print axioms actualPeriodicSmoothLift_gradient_ae
#print axioms actual_periodic_firstOrderLoad_split
#print axioms actual_periodic_scalar_matrix_HMinusOne_solution
end
end EMClassification.Tod3.SpinWeak
