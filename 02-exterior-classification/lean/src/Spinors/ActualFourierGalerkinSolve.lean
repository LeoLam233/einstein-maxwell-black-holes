import integration_tod3.SpinActualFourierTrialSpace
import integration_tod3.SpinActualPeriodicSourceSolve
import integration_tod3.SpinActualPeriodicHilbertEstimates
import integration_tod3.SpinActualFiniteGraphLaxMilgram

/-! The finite-dimensional, derivative-stable Fourier space is
inserted into the original actual H¹ graph. Lax–Milgram on its
closed range gives a true smooth Galerkin candidate on the SAME
physical cube; all equations are returned in actual chart form. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness Tod4
open scoped ContDiff ENNReal BigOperators
noncomputable section

def actualFourierTrialH1Lift (S : Finset PeriodFrequency) (S₀ : ∀ n∈S,n≠0) :
    actualFourierTrial S→ₗ[ℝ] ActualPeriodicH1 1 where
  toFun p := actualPeriodicSmoothLift 1 p.1 (actualFourierTrial_smooth_periodic p.2).1
    (actualFourierTrial_smooth_periodic p.2).2 (actualFourierTrial_meanZero S₀ p.2)
  map_add' p q := Subtype.ext (actualPeriodPair_add 1 p.1 q.1
    (actualFourierTrial_smooth_periodic p.2).1 (actualFourierTrial_smooth_periodic q.2).1)
  map_smul' c p := Subtype.ext (actualPeriodPair_smul 1 p.1
    (actualFourierTrial_smooth_periodic p.2).1 c)

set_option maxHeartbeats 1800000 in
theorem actual_periodic_Fourier_Galerkin
    (S : Finset PeriodFrequency) (S₀ : ∀ n∈S,n≠0)
    (A : Fin 3→Fin 3→CubePoint→ℝ) (hA : ∀ i j,ContDiff ℝ ∞ (A i j))
    (κ : ℝ) (hκ : 0<κ) (ell : ∀ x v,
      κ*writtenEllipticNorm v≤writtenEllipticEnergy (fun i j=>A i j x) v)
    (f : PeriodCellScalar 1) :
    ∃ u∈actualFourierTrial S,∀ v∈actualFourierTrial S,
      actualPeriodBilinear 1 A u v=-(∫ x,f x*v x ∂actualCubePeriodMeasure 1) := by
  let μ := actualCubePeriodMeasure 1
  let D := actualPeriodicSmoothCore 1
  let L := actualFourierTrialH1Lift S S₀
  let d := stationaryGraphCompleteGradient D
  let p := stationaryGraphCompleteScalar D
  let source : ActualPeriodicH1 1→L[ℝ] ℝ := -((innerSL ℝ f).comp p)
  have E := actualPeriodicH1_poincare 1 one_pos
  let P := Real.sqrt (1+(3/2)*(1:ℝ)^2)
  have P₀ : 0<P := E.1
  have P₁ (u : ActualPeriodicH1 1) : ‖u‖≤P*‖d u‖ := E.2 u
  have cA := fun i j=>(hA i j).continuous
  let B := periodGradMatrix A
  obtain ⟨C,C₀,hC⟩ := periodGradMatrix_bound 1 A cA
  have aB : AEStronglyMeasurable B μ := (periodGradMatrix_continuous A cA).aestronglyMeasurable
  let Bc := stationaryGraphL2Coefficient μ B aB C C₀ hC
  have eB : ∀ᵐ x ∂μ,∀ v : CubeGrad,κ*‖v‖^2≤ inner ℝ (B x v) v :=
    ae_of_all μ (fun x v=>periodGradMatrix_energy A x κ (ell x) v)
  have eBc (v : PeriodCellGradient 1) : κ*‖v‖^2≤ inner ℝ (Bc v) v :=
    stationaryGraphL2Coefficient_elliptic μ B aB C κ C₀ hC eB v
  obtain ⟨u,hu⟩ := finite_graph_restricted_weak_inverse L d Bc P κ P₀ hκ P₁ eBc source
  refine ⟨u.1,u.2,fun v hv=>?_⟩
  let V : actualFourierTrial S := ⟨v,hv⟩
  have hp := (actualFourierTrial_smooth_periodic u.2).1
  have hq := (actualFourierTrial_smooth_periodic hv).1
  rw [actual_periodBilinear_L2_inner 1 A cA C C₀ hC u.1 v hp hq,actual_periodScalar_pair 1 f v hq]
  exact hu V
#print axioms actualFourierTrialH1Lift
#print axioms actual_periodic_Fourier_Galerkin
end
end EMClassification.Tod3.SpinWeak
