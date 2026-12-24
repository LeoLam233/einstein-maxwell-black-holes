import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_ERNST_AND_SECOND_RADIAL_POTENTIAL_DESCEND_TO_THE_PHYSICAL_ORBIT_ON_EVERY_SECTION_AND_THEIR_OWN_HARMONIC_OUTER_TAIL_AUTOMATICALLY_ESCAPES_M73
import integration_tod3.RestActualOriginalOrbitGammaTail

/-! Uniformly along a moving angular ray, all time and spatial coefficients of
the old stationary quotient come from the actual unscaled ADM chart, while the
complex projective monopole is read on the actual physical section at each ray
point. Stationary translation cancels even an unbounded section clock. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function RestHarmonic SpinClifford Tod4 RestNewton
open scoped Topology ContDiff Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6400000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_one_registered_harmonic_end_chart_of_the_original_ADM_product_reads_the_same_projective_mass_on_every_actual_section_and_the_measured_old_stationary_norm_and_all_nine_quotient_limits_for_any_angular_ray
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (R:ℝ) (RP:D.productRadius≤R) (tgt:e.target={y|R<‖y‖})
    (cut:∀y∈e.target,(D.product (0,e.symm y)).val=restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (x:ℝ→SpaceModel) (rr:∀ᶠr:ℝ in atTop,‖x r‖=r):
    let w:=fun r=>(σ (e.symm (x r))).val
    let z:=fun r=>restTimeWrittenSlice τ (x r)
    let C:=D.A.toPhysicalChart
    let U:=fun r=>(1-knActualRawPhysicalMarkedErnst H D (w r))/2
    Tendsto (fun r:ℝ=>(r:ℂ)*U r) atTop (𝓝 (D.sameADMMass:ℂ)) ∧
      Tendsto (fun r=> -C.metric (z r) 0 0) atTop (𝓝 1) ∧
      Tendsto (fun r=>restActualPhysicalOrbitMetric C.metric (z r)) atTop (𝓝 (1:SpinRealMatrix)):=by
  intro w z C U
  let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
  have reg(y:SpaceModel)(hy:y∈e.target):
      C.ernst ψ (restTimeWrittenSlice τ y)=knActualRawPhysicalMarkedErnst H D (σ (e.symm y)).val:=by
    have yr:R<‖y‖:=by
      have hh:y∈{z:SpaceModel|R<‖z‖}:=tgt ▸ hy
      exact hh
    have marked:=kn_actual_the_very_same_original_physical_ernst_scalar_is_read_by_the_original_harmonic_ADM_chart_at_its_true_spacetime_point_not_at_a_fictitious_unboosted_section H τ D y (RP.trans_lt yr)
    change C.ernst ψ (restTimeWrittenSlice τ y)=knActualRawPhysicalMarkedErnst H D (restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) at marked
    rw [←cut y hy] at marked
    let q:=e.symm y
    let v:=σ q
    let a:=D.product.symm v
    have hp:D.product (a.1,a.2)=v:=D.product.apply_symm_apply v
    have hq:a.2=q:=by
      have o:=D.orbit a.1 a.2
      rw [hp] at o
      exact o.symm.trans (sec q)
    have fl:v.val=H.flow.eval a.1 (D.product (0,q)).val:=by
      calc v.val=(D.product (a.1,a.2)).val:=congrArg Subtype.val hp.symm
           _=H.flow.eval a.1 (D.product (0,a.2)).val:=D.flow _ _
           _=_:=by rw [hq]
    change C.ernst ψ (restTimeWrittenSlice τ y)=knActualRawPhysicalMarkedErnst H D v.val
    rw [fl,kn_actual_the_actual_marked_ernst_is_constant_along_the_very_same_original_Killing_flow H D _ (D.product (0,q)).property]
    exact marked
  let s:=max D.cutRadius 0+1
  have mono:=(rest_mass_actual_receipt_true_mass_and_both_charges_monopoles H τ D s ((le_max_left ..).trans_lt (lt_add_one _)) ((le_max_right ..).trans_lt (lt_add_one _)) x rr).1
  have ru:Tendsto (fun r:ℝ=>(r:ℂ)*U r) atTop (𝓝 (D.sameADMMass:ℂ)):=by
    have l:=mono.div_const (-2:ℂ)
    rw [show -2*(D.sameADMMass:ℂ)/(-2)=(D.sameADMMass:ℂ) by ring] at l
    apply l.congr'
    filter_upwards [rr,eventually_gt_atTop R] with r hr hx
    have valid:x r∈e.target:=by rw [tgt];change R<‖x r‖;rwa [hr]
    change (r:ℂ)*(C.ernst ψ (z r)-1)/(-2)=(r:ℂ)*((1-knActualRawPhysicalMarkedErnst H D (w r))/2)
    rw [reg (x r) valid];ring
  have old(i j:Ix4):Tendsto (fun r=>C.metric (z r) i j) atTop (𝓝 (originalRestFlatMetric i j)):=by
    have l:=(rest_actual_original_critical_read_on_any_moving_sphere D.critical (.inl (i,j)) x rr).1.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
    rw [mul_zero] at l
    have h:=l.add_const (originalRestFlatMetric i j)
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    change r*(C.metric (z r) i j-originalRestFlatMetric i j)*r⁻¹+originalRestFlatMetric i j=C.metric (z r) i j
    field_simp [rp.ne'];ring
  have tf:originalRestFlatMetric 0 0= -1:=(rest_actual_flat_time0_and_mixed 0).1
  have tm:Tendsto (fun r=> -C.metric (z r) 0 0) atTop (𝓝 1):=by
    have h:=(old 0 0).neg
    rw [tf,neg_neg] at h
    exact h
  refine ⟨ru,tm,tendsto_pi_nhds.mpr (fun i=>tendsto_pi_nhds.mpr (fun j=>?_))⟩
  have g:=(tm.mul (old i.succ j.succ)).add ((old 0 i.succ).mul (old 0 j.succ))
  rw [(rest_actual_flat_time0_and_mixed i).2,(rest_actual_flat_time0_and_mixed j).2,zero_mul,add_zero,one_mul,rest_original_flat_spatial_slot] at g
  have id:((1:SpinRealMatrix) i j)=(if i=j then 1 else 0):=by simp only [Matrix.one_apply]
  rw [id]
  exact g

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_one_registered_harmonic_end_chart_of_the_original_ADM_product_reads_the_same_projective_mass_on_every_actual_section_and_the_measured_old_stationary_norm_and_all_nine_quotient_limits_for_any_angular_ray
