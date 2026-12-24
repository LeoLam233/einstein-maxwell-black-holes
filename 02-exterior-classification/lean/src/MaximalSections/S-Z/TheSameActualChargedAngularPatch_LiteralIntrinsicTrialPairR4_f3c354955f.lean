import C30RTod5TheTrueFirstOrderChargedAngularDriftAndTheActualTestDifferentialGiveTheSameContinuousPairingAcrossThePhysicalSurfaceR2
import C30RTod5TheActualPositiveAffineWritingOfAnAngularChartPreservesTheUnweightedPhysicalDriftPairingR2
import C30RTod5OnePhysicalMeasuredAngularAtlasMakesItsFiniteActualL2PartitionAndBothNativeMapsInTheSameSquaresR2
import C30RSeatEndsTheRealEightChargedHorizonFieldsGenerateTheirOwnFinitePositiveAngularMeasureOnExactlyTheirSmallPhysicalGaussianRoomsR3

namespace EMClassification.Tod4
open C30RSeatEnds ClassificationInput WedgeEdge Tod3.StationaryTransform Tod3.ChartCovariance Tod3.StationaryPrimitive Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "D" => SpaceTimeModel

variable {M S:Type*} [TopologicalSpace M][ChartedSpace D M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]

/-- In the true affine square, the inverse metric scales by s⁻²,
both transported covectors by s, and the original area is handled
separately by its previously checked exact measured map. -/
theorem c30rTod5_the_affine_trial_square_reads_all_five_smooth_coefficients_and_its_one_actual_intrinsic_screen_pair
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (B:ActualOriginalAngleMetricAtlas Y)(μ:Measure Y)(i:Y)(P:C30RTod5MeasuredTrialSquare B μ i)
    (chart:B.chart i=c30rTod5PhysicalConvexAngularChart i
       ⟨Metric.ball (chartAt Ω i i) (A i).d,Metric.isOpen_ball⟩)
    (pos:∀ y∈Metric.ball (chartAt Ω i i) (A i).d,∀v:Ω,v≠0→
      0<c30rTod5ActualScreenDualPair ((A i).A.a (chargedGaussianAngleInjection y))
        ((A i).A.b (chargedGaussianAngleInjection y)) ((A i).A.c (chargedGaussianAngleInjection y)) v v) :
    ∃ a b c h k:Ω→ℝ,
      ContDiffOn ℝ ∞ a P.e.target ∧ ContDiffOn ℝ ∞ b P.e.target ∧ ContDiffOn ℝ ∞ c P.e.target ∧
      ContDiffOn ℝ ∞ h P.e.target ∧ ContDiffOn ℝ ∞ k P.e.target ∧
      (∀z∈P.e.target,∀v:Ω,v≠0→0<c30rTod5ActualScreenDualPair (a z) (b z) (c z) v v) ∧
      ∀ (u v:Y→ℝ),ContMDiff I₂ RModel ∞ u→ContMDiff I₂ RModel ∞ v→
        ∀ z∈P.e.target,
          c30rTod5ActualScreenDualPair (a z) (b z) (c z)
             (c30rTod5TruePairColumns (u∘P.e.symm) z) (c30rTod5TruePairColumns (v∘P.e.symm) z)+
          c30rTod5ActualScreenDualPair (a z) (b z) (c z)
             (u (P.e.symm z) • (h z,k z)) (c30rTod5TruePairColumns (v∘P.e.symm) z)=
          c30rTod5OriginalChargedJetFirstOrderPair (A i).A
             (u∘(chartAt Ω i).symm) (v∘(chartAt Ω i).symm) ((chartAt Ω i) (P.e.symm z)) := by
  classical
  let e:=P.e
  let q:=chartAt Ω i
  let E:=A i
  let F:=E.A
  let s:=P.scale
  let o:=c30rTod5ReadSameProductAngle (B.chart i i)
  let w:Ω:=((1/2:ℝ),(1/2:ℝ))
  let U(z:Ω):Ω:=o+s • (z-w)
  let L:=chargedGaussianAngleInjection
  let Z:=fun z:Ω=>L (U z)
  let d:=fun z=>gncScreenDet (F.a (Z z)) (F.b (Z z)) (F.c (Z z))
  let a:=fun z=>F.c (Z z)/(s^2*d z)
  let b:=fun z=> -F.b (Z z)/(s^2*d z)
  let c:=fun z=>F.a (Z z)/(s^2*d z)
  let h:=fun z=>s*F.h₁ (Z z)
  let k:=fun z=>s*F.h₂ (Z z)
  have raw(x:Y)(X:x∈e.source):x∈q.source ∧ q x∈Metric.ball (q i) E.d :=by
    have X':x∈(B.chart i).source:=P.source ▸ X
    rw [chart] at X'
    exact ⟨X'.1.1,X'.1.2⟩
  have exactU(z:Ω)(zE:z∈e.target):q (e.symm z)=U z:=by
    have eq:=congrArg c30rTod5ReadSameProductAngle (P.affine (e.symm z) (e.map_target zE))
    rw [e.right_inv zE,c30rTod5_read_write_same_product_angle] at eq
    change c30rTod5ReadSameProductAngle (B.chart i (e.symm z))=U z at eq
    rw [chart] at eq
    change c30rTod5ReadSameProductAngle (c30rTod5WriteSameProductAngle (q (e.symm z)))=U z at eq
    rwa [c30rTod5_read_write_same_product_angle] at eq
  have ub(z:Ω)(zE:z∈e.target):U z∈Metric.ball (q i) E.d:=by
    rw [←exactU z zE]
    exact (raw _ (e.map_target zE)).2
  have mem : MapsTo Z e.target (originalChargedGaussianWrittenRoom E.δ E.O):=by
    intro z zE
    have hz:actualSingleNullCollarRead (Z z)=(0,0,U z):=by
      ext <;> simp [Z,L,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
    rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,hz]
    have dp:=E.positive.1.trans_le E.width
    exact ⟨⟨neg_lt_zero.mpr dp,dp⟩,mem_univ _,E.ball (Metric.ball_subset_closedBall (ub z zE))⟩
  have Zs:ContDiff ℝ ∞ Z:=L.contDiff.comp (contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul s))
  have A₀:=F.aC.comp Zs.contDiffOn mem
  have B₀:=F.bC.comp Zs.contDiffOn mem
  have C₀:=F.cC.comp Zs.contDiffOn mem
  have ds:ContDiffOn ℝ ∞ d e.target:=(A₀.mul C₀).sub (B₀.pow 2)
  have denom:∀z∈e.target,s^2*d z≠0:=fun z Z=>mul_ne_zero (pow_ne_zero _ P.scalePos.ne')
     (F.positive _ (mem Z)).ne'
  have ds':ContDiffOn ℝ ∞ (fun z=>s^2*d z) e.target:=contDiffOn_const.mul ds
  refine ⟨a,b,c,h,k,C₀.div ds' denom,B₀.neg.div ds' denom,A₀.div ds' denom,
    (F.h₁C.comp Zs.contDiffOn mem).const_smul s,
    (F.h₂C.comp Zs.contDiffOn mem).const_smul s,?_,?_⟩
  · intro z Z
    exact (c30rTod5_the_actual_rescaled_screen_inverse_is_positive_and_reads_the_same_two_native_tangent_contractions
      s (F.a (L (U z))) (F.b (L (U z))) (F.c (L (U z))) P.scalePos (pos (U z) (ub z Z))).1
  · intro u v us vs z zE
    have sx: e.symm z∈q.source:=(raw _ (e.map_target zE)).1
    have uy: q.symm (U z)=e.symm z:=by rw [←exactU z zE,q.left_inv sx]
    have tar:U z∈q.target:=by rw [←exactU z zE];exact q.map_source sx
    have gb (f:Y→ℝ): f∘e.symm=ᶠ[𝓝 z]((f∘q.symm)∘U):=
      (e.open_target.eventually_mem zE).mono (fun j J=>by
        change f (e.symm j)=f (q.symm (U j))
        rw [←exactU j J,q.left_inv (raw _ (e.map_target J)).1])
    have diff (f:Y→ℝ)(fs:ContMDiff I₂ RModel ∞ f):
        DifferentiableAt ℝ (f∘q.symm) (U z):=
      ((contMDiffAt_iff_contDiffAt.mp ((fs _).comp _ ((contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=i)).contMDiffAt
         (q.open_target.mem_nhds tar)))).differentiableAt (by simp))
    let u₀:=u∘q.symm
    let v₀:=v∘q.symm
    let hb:Ω:=(F.h₁ (Z z),F.h₂ (Z z))
    have sa:=c30rTod5_a_true_affine_angular_scale_transports_both_native_scalar_derivatives_and_their_one_physical_drift_pairing
      s (F.a (Z z)) (F.b (Z z)) (F.c (Z z)) P.scalePos
      (pos (U z) (ub z zE)) o w z u₀ v₀ hb (diff u us) (diff v vs)
    have dr(f:Y→ℝ):c30rTod5TruePairColumns (f∘e.symm) z=c30rTod5TruePairColumns ((f∘q.symm)∘U) z:=by
      simp only [c30rTod5TruePairColumns,(gb f).fderiv_eq (𝕜:=ℝ)]
    have sum(a b c:ℝ)(v w p:Ω):c30rTod5ActualScreenDualPair a b c v p+
        c30rTod5ActualScreenDualPair a b c w p=c30rTod5ActualScreenDualPair a b c (v+w) p:=by
      simp only [c30rTod5ActualScreenDualPair,Prod.fst_add,Prod.snd_add];ring
    have actual:=c30rTod5_the_actual_raised_charged_drift_pairs_with_the_test_by_its_two_original_dual_metric_columns
      F u₀ v₀ (U z) (F.positive _ (mem zE)).ne'
    rw [exactU z zE]
    change _=c30rTod5OriginalChargedJetFirstOrderPair F u₀ v₀ (U z)
    rw [actual]
    simp only [sum]
    have dru:c30rTod5TruePairColumns (u∘P.e.symm) z=c30rTod5TruePairColumns (u₀∘U) z:=dr u
    have drv:c30rTod5TruePairColumns (v∘P.e.symm) z=c30rTod5TruePairColumns (v₀∘U) z:=dr v
    rw [dru,drv]
    have Hs : (h z,k z)=s • hb := rfl
    have uz:u (e.symm z)=u₀ (U z):=congrArg u uy.symm
    rw [Hs,uz]
    exact sa

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_affine_trial_square_reads_all_five_smooth_coefficients_and_its_one_actual_intrinsic_screen_pair