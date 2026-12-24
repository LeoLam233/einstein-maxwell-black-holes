import integration_tod3.RecoveryActualAllFourOriginalSectionJetsAreReadOnTheSameSmoothNativeTangentChart
import integration_tod3.RecoveryActualOriginalEqualitySlotsOnTheRegisteredStaticBranchProduceItsTrueForwardSection
import integration_tod3.RecoveryActualOriginalForwardMetricOnTheNativeGraphSuppliesTheHarmonicADMStaticRead
import TOD4_HORIZONTAL_ACTUAL_RANK_VECTORS_R2

/-! Transport the genuine section's six physical forward contractions
through its actual tangent map, for both original tensors at once.
A pointwise rank map is distinguished from a coordinate Jacobian.
The zero spatial entries of its one-form and its time entry fix its
action on arbitrary four-vectors; no inverse-field formula is assumed. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation StationaryRicci ChartCovariance StationaryTransform
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

theorem actual_recovery_static_horizontal_slots_transport_down_a_surjective_native_tangent_map
    {U V:Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (L:U→ₗ[ℝ]V) (onto:Surjective L) (N:ℝ) (h:SpinRealMatrix) (u:U) (T:V) (ax:L u=T)
    (t n:V→ₗ[ℝ]ℝ) (a:V→ₗ[ℝ]SpaceModel) (t' n':U→ₗ[ℝ]ℝ) (a':U→ₗ[ℝ]SpaceModel)
    (g b:V→ₗ[ℝ]V→ₗ[ℝ]ℝ) (g' b':U→ₗ[ℝ]U→ₗ[ℝ]ℝ)
    (time:∀v,t (L v)=t' v) (lapse:∀v,n (L v)=n' v) (space:∀v,a (L v)=a' v)
    (metric:∀v w,g (L v) (L w)=g' v w) (field:∀v w,b (L v) (L w)=b' v w)
    (localSlots:actualRecoveryForwardStaticSlots N h u t' n' a' g' b') :
    actualRecoveryForwardStaticSlots N h T t n a g b := by
  obtain ⟨tt,mix,sp,ff,elec,mag⟩:=localSlots
  refine ⟨by rw [←ax,metric];exact tt,?_,?_,by rw [←ax,field];exact ff,?_,?_⟩
  · intro v hv;obtain ⟨v,rfl⟩:=onto v
    rw [←ax,metric,metric];exact mix v ((time v).symm.trans hv)
  · intro v w hv hw;obtain ⟨v,rfl⟩:=onto v;obtain ⟨w,rfl⟩:=onto w
    rw [metric,space,space];exact sp v w ((time v).symm.trans hv) ((time w).symm.trans hw)
  · intro v hv;obtain ⟨v,rfl⟩:=onto v
    rw [←ax,field,field,lapse];exact elec v ((time v).symm.trans hv)
  · intro v w hv hw;obtain ⟨v,rfl⟩:=onto v;obtain ⟨w,rfl⟩:=onto w
    rw [field];exact mag v w ((time v).symm.trans hv) ((time w).symm.trans hw)

theorem actual_recovery_inverse_free_physical_gauge_fixes_the_rank_action_on_every_vector
    (K:ℝ) (w:Ix4→ℝ) (time:w 0=1-K) (space:∀i:Ix3,w i.succ=0) (v:SpaceTimeModel):
    actualRankA stationTime w K *ᵥ v.ofLp=(v+((1-K)*v 0/K) • eAxis 0).ofLp := by
  rw [actualHorizontalRank_mulVec,Fin.sum_univ_succ,time]
  simp only [space,zero_mul,Finset.sum_const_zero,add_zero]
  rfl

theorem actual_recovery_one_real_registered_native_rank_matrix_pulls_the_original_tensor_on_all_legs
    {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] (s:SpaceTimeModel→M) (G:MetricField M)
    (y:SpaceTimeModel) (B:Cov2) (c K:ℝ) (w:Ix4→ℝ) (time:w 0=1-K) (space:∀i:Ix3,w i.succ=0)
    (reg:B y=c • ((actualRankA stationTime w K).transpose*restMassActualNativeSpacetimeTensorPull s G y*actualRankA stationTime w K))
    (v z:SpaceTimeModel) :
    let a:=fun j:SpaceTimeModel=>j+((1-K)*j 0/K) • eAxis 0
    let L:=mfderiv NativeSpaceTimeModel STModel s y
    chartB B y v z=c*G (s y) (L (a v)) (L (a z)) := by
  intro a L
  have scl (A:FourMatrix) : frameTwoEval (c • A) v.ofLp z.ofLp=c*frameTwoEval A v.ofLp z.ofLp:=by
    simp only [frameTwoEval_read,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  rw [actualHorizontalChartB_frameEval,reg,scl,frameTwoEval_pull,
    actual_recovery_inverse_free_physical_gauge_fixes_the_rank_action_on_every_vector K w time space,
    actual_recovery_inverse_free_physical_gauge_fixes_the_rank_action_on_every_vector K w time space]
  exact congrArg (fun z:ℝ=>c*z) ((actualHorizontalChartB_frameEval (restMassActualNativeSpacetimeTensorPull s G) y (a v) (a z)).symm.trans
    (actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings G s y (a v) (a z)))

#print axioms actual_recovery_static_horizontal_slots_transport_down_a_surjective_native_tangent_map
#print axioms actual_recovery_inverse_free_physical_gauge_fixes_the_rank_action_on_every_vector
#print axioms actual_recovery_one_real_registered_native_rank_matrix_pulls_the_original_tensor_on_all_legs
end
end EMClassification.Tod3.Recovery