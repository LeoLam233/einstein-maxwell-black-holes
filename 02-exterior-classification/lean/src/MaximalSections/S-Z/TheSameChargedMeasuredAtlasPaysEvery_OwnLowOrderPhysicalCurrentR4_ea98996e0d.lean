import C30RTod5TheOneActualChargedGaussianAngularFamilyHasItsOwnFullSupportMeasuredAtlasAndTheSameIntrinsicDriftForEverySmoothTrial
import C30RTod5TheLiteralChargedAngularScreenSuppliesItsSmoothTrueWeightedAdjointCoefficientsAndTheExactRawTwoColumnEquationR2
import C30RTod5TheSameActualChartTurnsEachCompactAdjointDensityTestIntoTheNegativeOfItsOneOriginalAngularCurrentPairingR4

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
local notation "IE" => 𝓘(ℝ,E₂)
local notation "∂₀" => c30rTod5EuclideanAngularDerivative

variable {M S:Type*} [TopologicalSpace M][ChartedSpace D M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][Nonempty Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]
local notation "E₀" => (c30rTod5ActualSmoothAngularTrialFunctions (Y:=Y))

theorem c30rTod5_a_local_compact_adjoint_test_of_the_same_original_charged_measure_is_exactly_the_negative_intrinsic_first_order_pair
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (B:C30RTod5ActualChargedMeasuredTrialBook A)
    (i:Y)(O:Set E₂)(oo:IsOpen O)(Ot:O⊆(B.B.chart i).target)
    (a:Fin 2→Fin 2→E₂→ℝ)(b:Fin 2→E₂→ℝ)(as:∀k l,ContDiff ℝ ∞ (a k l))(bs:∀k,ContDiff ℝ ∞ (b k))
    (ar:∀z∈O,∀k l,a k l z=c30rTod5NativeAngularWeightedPrincipal (A i).A k l z)
    (br:∀z∈O,∀k,b k z=c30rTod5NativeAngularWeightedLower (A i).A k z)
    (p:E₂→ℝ)(ps:ContDiff ℝ ∞ p)(pk:HasCompactSupport p)(pt:tsupport p⊆O)
    (u:E₀)(g:E₂→ℝ)(gs:ContDiff ℝ ∞ g)(gu:EqOn g (u.val∘(B.B.chart i).symm) O):
    let e:=B.B.chart i
    let v:=c30rTod5ActualGlobalCompactAngularTest e p
    (∫x,u.val x*(c30rTod5ActualCompactAngularAreaTest B.B i (c30rTod5EuclideanAngularWeakOperator a b p)) x ∂B.μ)=
      -(∫x,(show ℝ from mfderiv I₂ I₁ v x (B.current u x)) ∂B.μ) := by
  classical
  intro e v
  let q:=chartAt Ω i
  let K:=c30rTod5ReadSameProductAngle
  let F:=c30rTod5WriteSameProductAngle
  let r:=A i
  let L:=chargedGaussianAngleInjection
  let U:=Metric.ball (q i) r.d
  have inv(z:E₂):e.symm z=q.symm (K z):=by
    change (B.B.chart i).symm z=_
    rw [B.chart i]
    rfl
  have raw(z:E₂)(Z:z∈e.target):K z∈U:=(B.target i z).1 Z
  have back(y:Ω)(Y:y∈U):F y∈e.target:=(B.target i _).2
    (show K (F y)∈U by rw [show K (F y)=y from c30rTod5_read_write_same_product_angle y];exact Y)
  have mem(z:E₂)(Z:z∈e.target):L (K z)∈originalChargedGaussianWrittenRoom r.δ r.O:=by
    have eq:actualSingleNullCollarRead (L (K z))=(0,0,K z):=by
      ext <;> simp [L,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
    rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,eq]
    have dp:=r.positive.1.trans_le r.width
    exact ⟨⟨neg_lt_zero.mpr dp,dp⟩,mem_univ _,r.ball (Metric.ball_subset_closedBall (raw z Z))⟩
  have rtarget(z:E₂)(Z:z∈e.target):K z∈q.target:=r.sub (r.ball (Metric.ball_subset_closedBall (raw z Z)))
  have sV:= (c30rTod5_the_same_compact_written_angular_test_is_one_global_smooth_trial_with_its_literal_physical_support
    e (B.forward i) p ps pk (pt.trans Ot))
  obtain ⟨pc,pr⟩:=c30rTod5_one_intrinsic_first_order_angular_drift_has_the_same_continuous_actual_test_pairing_in_every_native_room
    A u.val v u.property sV.1 (B.current u) (B.currentRead u)
  refine c30rTod5_the_same_actual_angular_adjoint_test_returns_the_negative_physical_current_in_the_original_area
    B.B B.μ B.area i (fun z Z=>(B.density i z Z).2) O oo Ot a b as bs p ps pk pt u.val u.val.continuous
    g gs gu (B.current u) pc ?_
  intro z Zo
  have Z:=Ot Zo
  let y:=K z
  let u₀:=u.val∘e.symm
  have fs:DifferentiableAt ℝ u₀ z:=
    (contMDiffAt_iff_contDiffAt.mp ((u.property _).comp z ((B.inverse i).contMDiffAt (e.open_target.mem_nhds Z)))).differentiableAt (by simp)
  have qS:q.symm y∈q.source:=q.map_target (rtarget z Z)
  have xp:q (e.symm z)=y:=by rw [inv,q.right_inv (rtarget z Z)]
  have pair:=pr i (e.symm z) (by rw [inv];exact qS) (by rw [xp];exact raw z Z)
  change (show ℝ from mfderiv I₂ I₁ v (e.symm z) (B.current u (e.symm z)))=
    c30rTod5OriginalChargedJetFirstOrderPair r.A (u.val∘q.symm) (v∘q.symm) (q (e.symm z)) at pair
  rw [xp] at pair
  have ug:(u.val∘q.symm)=u₀∘F:=by
    funext t
    change u.val (q.symm t)=u.val (e.symm (F t))
    rw [inv,c30rTod5_read_write_same_product_angle]
  have vg:(v∘q.symm)=ᶠ[𝓝 y]p∘F:=by
    filter_upwards [Metric.isOpen_ball.eventually_mem (raw z Z)] with t ht
    change v (q.symm t)=p (F t)
    have eqq:e.symm (F t)=q.symm t:=by rw [inv,c30rTod5_read_write_same_product_angle]
    rw [←eqq]
    exact sV.2.2.2 _ (back t ht)
  have ρ:B.B.realDensity i z=c30rTod5NativeAngularScreenRho r.A z:=(B.density i z Z).1
  have aeq:c30rTod5OriginalChargedJetFirstOrderPair r.A (u.val∘q.symm) (v∘q.symm) y=
       c30rTod5OriginalChargedJetFirstOrderPair r.A (u₀∘F) (p∘F) y:=by
    dsimp only [c30rTod5OriginalChargedJetFirstOrderPair]
    rw [ug,vg.fderiv_eq (𝕜:=ℝ)]
  change B.B.realDensity i z*(show ℝ from mfderiv I₂ I₁ v (e.symm z) (B.current u (e.symm z)))=_
  rw [ρ,pair,aeq]
  simp_rw [ar z Zo,br z Zo]
  exact c30rTod5_the_native_weighted_angular_adjoint_coefficients_pay_the_actual_raw_covector_pair
    r.A z (mem z Z) u₀ p fs (ps.contDiffAt.differentiableAt (by simp))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_a_local_compact_adjoint_test_of_the_same_original_charged_measure_is_exactly_the_negative_intrinsic_first_order_pair