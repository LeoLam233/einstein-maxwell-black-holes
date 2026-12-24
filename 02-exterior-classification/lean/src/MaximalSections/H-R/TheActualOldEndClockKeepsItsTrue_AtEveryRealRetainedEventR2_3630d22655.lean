import C30RTod5TheOriginalPhysicalEndClocksCanStartAtTheirOwnLateDepthAndMatchTheSameHarmonicReceiptR2
import TOD4_TOD5_GRAPH_ACTUAL_THE_TWO_SLOW_OFFSETS_AND_ONE_SMOOTH_MATCH_PRESERVE_THE_TRUE_TEMPORAL_CONE_IN_EACH_ORIGINAL_SCALED_END_ROOM_R2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

set_option maxHeartbeats 0 in
/-- One fixed positive allowable slope of a radial wall survives
at every actual deep end event, before any angular buffer or late
filling is selected. This applies to both signs and arbitrary
additive radial and temporal offsets. -/
theorem c30rTod5_the_true_deep_clock_keeps_whole_retained_future_temporality_for_every_slow_original_logarithmic_wall
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (U:Set (OrbitSpace H.flow H.outside))(depth:OrbitSpace H.flow H.outside→ℝ)(E:C30RTod5ActualDeepEndClock N U depth)
    (openU:IsOpen (c30rTod5ActualPhysicalSaturation N U)):
    ∃ c>0,c≤1/2 ∧
      ∀ a:ℝ→ℝ,
      ContDiff ℝ ∞ a→(∀r,|deriv a r|≤c)→
      let σ:=fun p=>E.t p+a (E.ell p)
      ContMDiffOn STModel RModel ∞ σ (c30rTod5ActualPhysicalSaturation N U) ∧
      ∀p∈c30rTod5ActualPhysicalSaturation N U,∀v:TVec p,FutureCausal H.g H.timeDirection p v→
        0<actualStationaryRealTangent (mfderiv STModel RModel σ p v):=by
  let c:=min (1/2:ℝ) (E.c/(4*E.k))
  have cp:0<c:=lt_min (by norm_num) (div_pos E.cp (mul_pos (by norm_num) E.kp))
  have small:c<E.c/(2*E.k):=(min_le_right _ _).trans_lt (by
    have h:E.c/(4*E.k)=E.c/(2*E.k)/2:=by field_simp [E.kp.ne'];ring
    rw [h]
    exact half_lt_self (div_pos E.cp (mul_pos (by norm_num) E.kp)))
  refine ⟨c,cp,min_le_left _ _,?_⟩
  intro a aC aB σ
  have fs:ContMDiffOn STModel RModel ∞ σ (c30rTod5ActualPhysicalSaturation N U):=
    E.tS.add (aC.contMDiff.comp_contMDiffOn E.ellS)
  refine ⟨fs,?_⟩
  intro p pp v fv
  let O:=c30rTod5ActualPhysicalSaturation N U
  have NH:O∈𝓝 p:=openU.mem_nhds pp
  have tD:MDifferentiableAt STModel RModel E.t p:=(E.tS.contMDiffAt NH).mdifferentiableAt (by simp)
  have lD:MDifferentiableAt STModel RModel E.ell p:=(E.ellS.contMDiffAt NH).mdifferentiableAt (by simp)
  have σD:MDifferentiableAt STModel RModel σ p:=(fs.contMDiffAt NH).mdifferentiableAt (by simp)
  obtain ⟨L,hball,hR⟩:=E.frame p pp
  let T:=fderiv ℝ (actualGraphWriteOwnEndClock p L E.t) 0
  let R:=fderiv ℝ (actualGraphWriteOwnEndClock p L E.ell) 0
  let K:=H.actualGraphOwnScaledTemporalCone p L
  obtain ⟨ts,_,tRead⟩:=actualGraph_original_end_clock_written_in_a_true_scaled_frame p L E.t tD
  obtain ⟨ls,l₀,_⟩:=actualGraph_original_end_clock_written_in_a_true_scaled_frame p L E.ell lD
  obtain ⟨_,_,read⟩:=actualGraph_original_end_clock_written_in_a_true_scaled_frame p L σ σD
  have Tmem:T∈K:=fun v hv=>(tRead v).symm ▸ E.future p pp v hv
  have Tp:0<‖T‖:=by
    apply norm_pos_iff.mpr
    intro Z
    have Y:FutureCausal H.g H.timeDirection p (H.timeDirection p):=
      ⟨(H.timelike_direction p).le,H.timelike_direction p⟩
    have h:=Tmem (H.timeDirection p) Y
    change 0<T (L.symm (chartForward p p (H.timeDirection p))) at h
    rw [Z,ContinuousLinearMap.zero_apply] at h
    exact (lt_irrefl (0:ℝ)) h
  let w:=a∘actualGraphWriteOwnEndClock p L E.ell
  have aD:HasDerivAt a (deriv a (E.ell p)) ((actualGraphWriteOwnEndClock p L E.ell) 0):=by
    rw [l₀];exact (aC.differentiable (by simp) _).hasDerivAt
  have dW:HasFDerivAt w ((deriv a (E.ell p)) • R) 0:=aD.comp_hasFDerivAt 0 ls.hasFDerivAt
  have inW:fderiv ℝ (actualGraphWriteOwnEndClock p L σ) 0∈K:=by
    change fderiv ℝ (actualGraphWriteOwnEndClock p L E.t + w) 0∈K
    rw [(ts.hasFDerivAt.add dW).fderiv]
    exact actualStationary_end_time_small_offset_preserves_same_cone K T R E.c E.k _ Tp E.cp E.kp hball hR
      ((aB _).trans_lt small)
  exact (read v) ▸ inW v fv

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_deep_clock_keeps_whole_retained_future_temporality_for_every_slow_original_logarithmic_wall
