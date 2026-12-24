import TOD6_OTHER_END_ACTUAL_A_CLOSED_ORIGINAL_RADIAL_FLIGHT_SUPPLIES_THE_RADIAL_COVARIANT_DERIVATIVE_OF_ITS_SMOOTH_PHYSICAL_SCREEN_FAMILY_AT_BOTH_ENDPOINTS
import TOD6_OTHER_END_ACTUAL_THE_RADIAL_LONGITUDINAL_COMMUTATOR_NEEDS_ONLY_TIME_GERMS_ALONG_EACH_FIXED_RADIUS_AND_NOT_A_SECOND_SHEET_BEYOND_THE_PHYSICAL_SEGMENT_R3
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1000000

/-- Move the central κ to every b along the same fixed-ray surface.
True flights are requested only on [0,1]; one never differentiates a
radial law in another screen direction or enters fake radial germs
at its two endpoints. -/
theorem other_end_actual_original_closed_screen_flights_propagate_the_central_longitudinal_kappa_without_extra_derivative_receipts
    (G:Cov2) {O:Set SpaceTimeModel} (j K:ℝ×ℝ→SpaceTimeModel) (s₀ κ:ℝ)
    (hG:∀ r∈Icc (0:ℝ) 1,∀ᶠ w in 𝓝 (j (s₀,r)),MetricConnectionAt G w)
    (hj:∀ r∈Icc (0:ℝ) 1,ContDiffAt ℝ (1+1) j (s₀,r))
    (hK:∀ r∈Icc (0:ℝ) 1,ContDiffAt ℝ (1+1) K (s₀,r))
    (hStrip:∀ᶠ u:ℝ in 𝓝 s₀,∃ c:ℝ→GeodesicState,∃ V:ℝ→SpaceTimeModel,
      TrueGeodesicArc G O c (Icc (0:ℝ) 1) ∧ ParallelAlong G c V ∧
      ∀ r∈Icc (0:ℝ) 1,(c r).1=j (u,r) ∧ V r=K (u,r))
    (hR:∀ r∈Icc (0:ℝ) 1,chartR G (j (s₀,r)) (fderiv ℝ j (s₀,r) (0,1))
      (fderiv ℝ j (s₀,r) (1,0)) (K (s₀,r))=0)
    (h₀:normCutPullNabla G j K (s₀,0) (1,0)=κ • K (s₀,0)) :
    ∀ r∈Icc (0:ℝ) 1,normCutPullNabla G j K (s₀,r) (1,0)=κ • K (s₀,r) := by
  let W:=fun y:ℝ×ℝ => normCutPullNabla G j K y (1,0)
  have hPar (r:ℝ) (hr:r∈Icc (0:ℝ) 1) : ∀ᶠ s:ℝ in 𝓝 s₀,normCutPullNabla G j K (s,r) (0,1)=0 := by
    have hP : ContinuousAt (fun s:ℝ => (s,r)) s₀ := continuousAt_id.prodMk continuousAt_const
    have hJ' := hP.tendsto.eventually ((hj r hr).eventually (by norm_num))
    have hK' := hP.tendsto.eventually ((hK r hr).eventually (by norm_num))
    filter_upwards [hStrip,hJ',hK'] with u hu hj' hk'
    obtain ⟨c,V,hc,hV,hSame⟩ := hu
    exact other_end_actual_closed_radial_geodesic_values_determine_the_true_radial_covariant_screen_derivative G j K u r hr
      (hj'.differentiableAt (by norm_num)) (hk'.differentiableAt (by norm_num)) c V hc hV hSame
  have hCov (r:ℝ) (hr:r∈Icc (0:ℝ) 1) : normCutPullNabla G j W (s₀,r) (0,1)=0 :=
    other_end_actual_radial_clock_covariant_commutator_on_the_native_closed_strip G j K s₀ r
      (hG r hr) (hj r hr) (hK r hr) (hPar r hr) (hR r hr)
  have hDW (r:ℝ) (hr:r∈Icc (0:ℝ) 1) : DifferentiableAt ℝ W (s₀,r) :=
    other_end_actual_covariant_derivative_field_on_the_original_C2_sheet_is_differentiable G j K (s₀,r) (1,0)
      (hG r hr).self_of_nhds (hj r hr) (hK r hr)
  let c:=fun r:ℝ => (j (s₀,r),fderiv ℝ j (s₀,r) (0,1))
  have hΓ : ContinuousOn (fun r => chartGamma G (c r).1 (c r).2) (Icc (0:ℝ) 1) := by
    intro r hr
    have hP : ContinuousAt (fun q:ℝ => (s₀,q)) r := continuousAt_const.prodMk continuousAt_id
    have hv : ContinuousAt (fun q:ℝ => fderiv ℝ j (s₀,q) (0,1)) r :=
      ((hj r hr).fderiv_right_succ.continuousAt.clm_apply continuousAt_const).comp hP
    have hC : ContinuousAt (fun s:ℝ => j (s₀,s)) r :=
      (hj r hr).continuousAt.comp (f:=fun q:ℝ => (s₀,q)) hP
    have hConn : ContinuousAt (fun s:ℝ => chartGamma G (j (s₀,s))) r :=
      (hG r hr).self_of_nhds.Γ.continuousAt.comp (f:=fun s:ℝ => j (s₀,s)) hC
    exact (hConn.clm_apply hv).continuousWithinAt
  have hPT : ParallelAlong G c (fun r:ℝ => K (s₀,r)) := by
    intro r hr
    have hE : HasDerivAt (fun q:ℝ => (s₀,q)) ((0,1):ℝ×ℝ) r :=
      (hasDerivAt_const r s₀).prodMk (hasDerivAt_id' r)
    have h0 := (hPar r hr).self_of_nhds
    change fderiv ℝ K (s₀,r) (0,1)+chartGamma G (c r).1 (c r).2 (K (s₀,r))=0 at h0
    change HasDerivAt (fun q:ℝ => K (s₀,q)) (0-chartGamma G (c r).1 (c r).2 (K (s₀,r))) r
    rw [←eq_sub_of_add_eq h0]
    exact ((hK r hr).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r hE
  have hLine (r:ℝ) : (s₀,0)+r • ((0,1):ℝ×ℝ)=(s₀,r) := by apply Prod.ext <;> simp
  have h := horizon_actual_tube_radial_parallel_factor G j K W (s₀,0) (0,1) κ
    (fun r hr => by rw [hLine];exact hDW r hr) (fun r hr => by rw [hLine];exact hCov r hr)
  simp_rw [hLine] at h
  exact h hΓ hPT h₀

end
end EMClassification
#print axioms EMClassification.other_end_actual_original_closed_screen_flights_propagate_the_central_longitudinal_kappa_without_extra_derivative_receipts
