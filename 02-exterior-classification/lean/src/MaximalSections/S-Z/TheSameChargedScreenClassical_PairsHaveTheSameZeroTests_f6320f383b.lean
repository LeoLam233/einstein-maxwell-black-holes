import C30RTod5TheActualChargedBookWritesTheSameSmoothEllipticRowsAndIntrinsicMassCurrentThroughoutEveryNativeAngleR4
import C30RTod5TheSameChargedMeasuredAtlasPaysEveryTrueCompactAdjointTestThroughItsOwnLowOrderPhysicalCurrentR4
import C30RTod5TheTrueCompactAngularStokesPartitionPatchesOnePhysicalDivergenceAndItsExactPairingWithEveryGlobalSmoothScalarR2
import C30RTod5AllActualPointsOfTheSameChargedMeasuredHorizonHaveRetainedExactSmoothUniformlyEllipticAdjointRoomsR2
import C30RTod5OnePhysicalMeasuredAngularAtlasMakesItsFiniteActualL2PartitionAndBothNativeMapsInTheSameSquaresR2
import C30RTod5TheActualCompactAdjointWeakIdentityIsTheSameDistributionalIntegralOfTheTrueAngularDivergenceR2

namespace EMClassification.Tod4
open C30RSeatEnds WedgeEdge ClassificationInput Tod3.Recovery Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E₂" => LabelPlane
local notation "D" => SpaceTimeModel
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "∂₀" => c30rTod5EuclideanAngularDerivative

variable {M S:Type*} [TopologicalSpace M][ChartedSpace D M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][Nonempty Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]
local notation "E₀" => (c30rTod5ActualSmoothAngularTrialFunctions (Y:=Y))

theorem c30rTod5_one_classical_zero_angular_divergence_kills_every_smooth_intrinsic_pair_in_its_same_physical_area
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (B:C30RTod5ActualChargedMeasuredTrialBook A)
    (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i))
    (u:E₀)
    (pde:∀i z,z∈(B.B.chart i).target→
      c30rTod5ActualAngularNativeDivergenceOperator (c30rTod5NativeAngularWeightedPrincipal (A i).A)
        (c30rTod5NativeAngularWeightedLower (A i).A) (u.val∘(B.B.chart i).symm) z=0):
    ∀ψ:Y→ℝ,ContMDiff I₂ I₁ ∞ ψ→
      (∫x,(show ℝ from mfderiv I₂ I₁ ψ x (B.current u x)) ∂B.μ)=0 := by
  classical
  let μ:=B.μ
  letI:IsFiniteMeasure μ:=B.finite
  let e:=B.B.chart
  let δ(i:Y)(w:E₂)(W:w∈(e i).target):0<B.B.realDensity i w:=(B.density i w W).2
  obtain ⟨N,S,χ,loc,cut,one,_,_,_⟩:=
    c30rTod5_the_actual_measured_angle_family_has_a_finite_native_square_partition_with_its_own_original_L2_reconstruction
      B.B μ B.area δ B.forward B.inverse
  let I:=↥N
  let label(k:I):=k.val
  let E(k:I)(x:Y):ℝ:=0
  let g(k:I):=u.val∘(e (label k)).symm
  let J(k:I)(l:Fin 2)(z:E₂):ℝ:=
    (∑j:Fin 2,c30rTod5NativeAngularWeightedPrincipal (A (label k)).A l j z*∂₀ j (g k) z)+
      c30rTod5NativeAngularWeightedLower (A (label k)).A l z*g k z
  have col(k:I):=
    c30rTod5_the_differential_of_the_measured_charged_chart_writes_its_actual_intrinsic_current_as_the_same_weighted_rows A B owns (label k) u
  have pay(k:I)(z:E₂)(Z:z∈(e (label k)).target):
    (∑l:Fin 2,fderiv ℝ (J k l) z (knActualAngularAxis l))=B.B.realDensity (label k) z*E k ((e (label k)).symm z):=by
    rw [show E k ((e (label k)).symm z)=0 from rfl,mul_zero]
    exact pde (label k) z Z
  obtain ⟨_,_,test⟩:=
    c30rTod5_the_one_compact_physical_angular_current_has_exact_global_test_pairings_by_its_original_local_divergences
      B.B μ B.area B.forward B.inverse label χ (fun k=>(cut k).1)
      (fun k=>((S k).source ▸ (cut k).2.2.1)) one (B.current u)
      (fun v vs=>(c30rTod5_one_intrinsic_first_order_angular_drift_has_the_same_continuous_actual_test_pairing_in_every_native_room
        A u.val v u.property vs _ (B.currentRead u)).1) knActualAngularAxis J E
      (fun k l=>((col k).1 l).of_le (by simp)) (fun _=>continuousOn_const) (fun k=>(col k).2) pay
  intro ψ ψs
  have P:=test ψ ψs
  simp only [E,mul_zero,Finset.sum_const_zero,integral_zero] at P
  exact neg_eq_zero.mp P.symm

theorem c30rTod5_the_zero_intrinsic_angular_test_is_every_actual_local_measured_adjoint_test_of_the_same_scalar
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (B:C30RTod5ActualChargedMeasuredTrialBook A)(u:E₀)
    (zero:∀ψ:Y→ℝ,ContMDiff I₂ I₁ ∞ ψ→
      (∫x,(show ℝ from mfderiv I₂ I₁ ψ x (B.current u x)) ∂B.μ)=0)
    (i:Y)(z:E₂)(Z:z∈(B.B.chart i).target)(R:C30RTod5ActualChargedAdjointRoom A B i z)
    (p:E₂→ℝ)(ps:ContDiff ℝ ∞ p)(pk:HasCompactSupport p)(pt:tsupport p⊆R.O):
    (∫x,u.val x*(c30rTod5ActualCompactAngularAreaTest B.B i
      (c30rTod5EuclideanAngularWeakOperator R.a R.b p)) x ∂B.μ)=0 := by
  let e:=B.B.chart i
  let v:=c30rTod5ActualGlobalCompactAngularTest e p
  have vS:ContMDiff I₂ I₁ ∞ v:=
    (c30rTod5_the_same_compact_written_angular_test_is_one_global_smooth_trial_with_its_literal_physical_support
      e (B.forward i) p ps pk (pt.trans R.actual)).1
  have us:ContDiffOn ℝ ∞ (u.val∘e.symm) e.target:=by
    intro t T
    exact (contMDiffAt_iff_contDiffAt.mp ((u.property _).comp t
      ((B.inverse i).contMDiffAt (e.open_target.mem_nhds T)))).contDiffWithinAt
  obtain ⟨g,gs,gr⟩:=R.extend _ us
  have pair:=c30rTod5_a_local_compact_adjoint_test_of_the_same_original_charged_measure_is_exactly_the_negative_intrinsic_first_order_pair
    A B i R.O R.O.isOpen R.actual R.a R.b R.aS R.bS R.aRead R.bRead p ps pk pt u g gs gr
  exact pair.trans (by rw [show (∫x,(show ℝ from mfderiv I₂ I₁ v x (B.current u x)) ∂B.μ)=0 from zero v vS,neg_zero])

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_classical_zero_angular_divergence_kills_every_smooth_intrinsic_pair_in_its_same_physical_area
#print axioms EMClassification.Tod4.c30rTod5_the_zero_intrinsic_angular_test_is_every_actual_local_measured_adjoint_test_of_the_same_scalar
