import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_CLOSED_RADIAL_FAMILY_FORCES_THE_SAME_LONGITUDINAL_KAPPA_AT_EVERY_RADIUS_FROM_ITS_TRUE_PARALLEL_FLIGHTS_R4
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1000000

/-- The curvature input here is R(v,αK)βK on the actual measured
geodesic speed v, exactly the output of the original zero-area
room. It is not a statement about the unknown covariant time
derivative. Its closed-segment speed is recovered including both ends. -/
theorem other_end_actual_true_radial_speed_curvature_and_native_radical_clock_force_the_same_central_kappa_on_the_entire_disk
    (G:Cov2) {O:Set SpaceTimeModel} (j K:ℝ×ℝ→SpaceTimeModel) (s₀ κ:ℝ)
    (hG:∀ r∈Icc (0:ℝ) 1,∀ᶠ w in 𝓝 (j (s₀,r)),MetricConnectionAt G w)
    (hj:∀ r∈Icc (0:ℝ) 1,ContDiffAt ℝ (1+1) j (s₀,r))
    (hK:∀ r∈Icc (0:ℝ) 1,ContDiffAt ℝ (1+1) K (s₀,r))
    (hStrip:∀ᶠ u:ℝ in 𝓝 s₀,∃ c:ℝ→GeodesicState,∃ V:ℝ→SpaceTimeModel,
      TrueGeodesicArc G O c (Icc (0:ℝ) 1) ∧ ParallelAlong G c V ∧
      ∀ r∈Icc (0:ℝ) 1,(c r).1=j (u,r) ∧ V r=K (u,r) ∧
        ∀ a b:ℝ,chartR G (c r).1 (c r).2 (a • V r) (b • V r)=0)
    (hClock:∀ r∈Icc (0:ℝ) 1,∃ a:ℝ,fderiv ℝ j (s₀,r) (1,0)=a • K (s₀,r))
    (h₀:normCutPullNabla G j K (s₀,0) (1,0)=κ • K (s₀,0)) :
    ∀ r∈Icc (0:ℝ) 1,normCutPullNabla G j K (s₀,r) (1,0)=κ • K (s₀,r) := by
  apply other_end_actual_original_closed_screen_flights_propagate_the_central_longitudinal_kappa_without_extra_derivative_receipts G j K s₀ κ hG hj hK
  · filter_upwards [hStrip] with u hu
    obtain ⟨c,V,hc,hV,h⟩:=hu
    exact ⟨c,V,hc,hV,fun r hr => ⟨(h r hr).1,(h r hr).2.1⟩⟩
  · obtain ⟨c,V,hc,_,h⟩:=hStrip.self_of_nhds
    intro r hr
    obtain ⟨a,ha⟩:=hClock r hr
    have hE : HasDerivAt (fun q:ℝ => (s₀,q)) ((0,1):ℝ×ℝ) r :=
      (hasDerivAt_const r s₀).prodMk (hasDerivAt_id' r)
    have hDS : HasDerivWithinAt (fun q:ℝ => (c q).1) (fderiv ℝ j (s₀,r) (0,1)) (Icc (0:ℝ) 1) r :=
      (((hj r hr).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r hE).hasDerivWithinAt.congr
        (fun q hq => (h q hq).1) (h r hr).1
    have hU:=uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) r hr
    have hVel : fderiv ℝ j (s₀,r) (0,1)=(c r).2 :=
      (hDS.derivWithin hU).symm.trans ((hc.position_jet hr).hasDerivWithinAt.derivWithin hU)
    have hTwo:=(h r hr).2.2 a 1
    rw [(h r hr).1,(h r hr).2.1,one_smul] at hTwo
    rw [ha,hVel]
    exact hTwo
  · exact h₀

end
end EMClassification
#print axioms EMClassification.other_end_actual_true_radial_speed_curvature_and_native_radical_clock_force_the_same_central_kappa_on_the_entire_disk
