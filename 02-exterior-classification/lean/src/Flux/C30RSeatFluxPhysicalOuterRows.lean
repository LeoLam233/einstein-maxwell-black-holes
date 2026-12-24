import _native_ldh_flux_15.C30RSeatFluxTrueFirstRows
import _native_ldh_flux_15.C30RSeatFluxPullback

/-! All four actual Maxwell identities on a genuine overlap of the original
rotating chart and the true 3D horizontal graph. The sole first-order matching
is the image of the three *geometric frame legs*, not a Maxwell derivative. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd SwitchedFlux PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance Recovery KNConverse EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
local notation "E" => SpaceTimeModel

theorem native_geometric_overlap_supplies_all_four_physical_Maxwell_rows
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F K:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F K)
    (safe:∀z∈Ω,0<1+g z 0 0) (h:SpatialCov2) (x:SpaceModel)
    (I:SpaceModel→E) (D:SpaceModel→L[ℝ]E) (DI:HasFDerivAt I D x) (inside:I x∈Ω):
    let y:=I x
    let U:=originalU Er
    let t:=Real.pi/2
    let w:=fun _:ℝ=>actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U t)
    let G:=registeredAngleMetric g U w t
    let A:=registeredAngleFirst U Φ F K w t
    let B:=registeredAngleSecond U K w t
    let V:=knActualOriginalReducedSecondPotential Er
    let J:=knActualNativeHorizontalSpinTetrad G y
    let L:=actualRecoveryNativeSpatialFrameBlock J
    let N:=restMassTrueGraphLapse G y
    let X:=L⁻¹ *ᵥ (actualRecoveryTrueProductShift G y).ofLp
    let e:=fun C:E→Two=>actualPairElectricWritten (readRealTwo C) y J
    let m:=fun C:E→Two=>actualPairMagneticWritten G (readRealTwo C) y J 1
    let E₀:=fun q=>Er (I q)
    let C₀:=fun q=>Φ (I q)
    (∀v:Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) v) →
    (∀i:Ix3,D (nativePhysicalLeg h x i)=WithLp.toLp 2 (J *ᵥ frameUnit i.succ)) →
    actualNativeFrameD h (fun q=>(actualWeakErnstP E₀ q).re) x=N • e B-cross3 X (m B) ∧
    actualNativeFrameD h (fun q=> -(actualWeakErnstP E₀ q).im) x=(-N) • m B-cross3 X (e B) ∧
    actualNativeFrameD h (fun q=>(actualWeakErnstC E₀ C₀ q).re) x=(-N) • e A+cross3 X (m A) ∧
    actualNativeFrameD h (fun q=>(actualWeakErnstC E₀ C₀ q).im) x=(-N) • m A-cross3 X (e A) := by
  intro y U t w G A B V J L N X e m E₀ C₀ pos same
  let C:=fun z=>Φ z/U z
  have un:U y≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator Ω g Er Φ F K P y inside (safe y inside)
  have ud:DifferentiableAt ℝ U y:=(((actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth) y inside).contDiffAt (P.ernst.isOpen.mem_nhds inside)).differentiableAt (by simp)
  have pd:DifferentiableAt ℝ Φ y:=((P.phiSmooth y inside).contDiffAt (P.ernst.isOpen.mem_nhds inside)).differentiableAt (by simp)
  have iv:DifferentiableAt ℝ (fun z=>(U z)⁻¹) y:=ud.inv un
  have cd:DifferentiableAt ℝ C y:=by
    apply (pd.mul iv).congr_of_eventuallyEq
    exact Eventually.of_forall (fun z=>show Φ z/U z=Φ z*(U z)⁻¹ from div_eq_mul_inv _ _)
  have Vval:V=(fun z=> -(1-U z)/U z):=by
    funext z;change -(sinAngle (Real.pi/2))*(1-U z)/chiAngle (U z) (Real.pi/2)=_
    rw [kn_sZero_actual_angle_uses_U,show sinAngle (Real.pi/2)=1 by simp [sinAngle],neg_one_mul]
  have vd:DifferentiableAt ℝ V y:=by
    rw [Vval]
    have one:DifferentiableAt ℝ (fun _:E=>(1:ℂ)) y:=differentiableAt_const _
    apply ((one.sub ud).neg.mul iv).congr_of_eventuallyEq
    exact Eventually.of_forall (fun z=>show -(1-U z)/U z= -(1-U z)*(U z)⁻¹ from div_eq_mul_inv _ _)
  have ur:∀ᶠq in 𝓝 x,U (I q)≠0:=
    DI.continuousAt.tendsto.eventually (ud.continuousAt.eventually_ne un)
  have preg:∀ᶠq in 𝓝 x,actualWeakErnstP E₀ q= -(V (I q)):=by
    filter_upwards [ur] with q uq
    rw [Vval]
    change (U (I q))⁻¹-1= -(-(1-U (I q))/U (I q))
    field_simp [uq] <;> ring
  have pr:(fun q=>(actualWeakErnstP E₀ q).re)=ᶠ[𝓝 x] fun q=> -(V (I q)).re:=
    preg.mono (fun q eq=>by change (actualWeakErnstP E₀ q).re= -(V (I q)).re; rw [eq,Complex.neg_re])
  have bi:(fun q=> -(actualWeakErnstP E₀ q).im)=ᶠ[𝓝 x] fun q=>(V (I q)).im:=
    preg.mono (fun q eq=>by change -(actualWeakErnstP E₀ q).im=(V (I q)).im; rw [eq,Complex.neg_im,neg_neg])
  have f1:=first_potential_on_the_actual_original_chart_has_both_paper_signed_rows_in_its_genuine_horizontal_frame Ω g Er Φ F K P safe y inside pos
  have f2:=kn_actual_the_second_true_potential_in_its_original_positive_horizontal_room_has_its_two_intrinsic_three_direction_rows_dp_and_db_from_the_full_Maxwell_and_dual_in_the_preferred_spin_frame_without_any_cost_or_curl_hypothesis Ω g Er Φ F K P safe y inside pos
  refine ⟨funext (fun i=>?_ ),funext (fun i=>?_ ),funext (fun i=>?_ ),funext (fun i=>?_ )⟩
  · exact (registered_chart_lift_reads_the_physical_scalar_differential h x I D DI _ _ pr
      ((Complex.reCLM.differentiableAt.comp y vd).neg) i _ (same i)).trans (f2 i).1
  · exact (registered_chart_lift_reads_the_physical_scalar_differential h x I D DI _ _ bi
      (Complex.imCLM.differentiableAt.comp y vd) i _ (same i)).trans (f2 i).2
  · exact (registered_chart_lift_reads_the_physical_scalar_differential h x I D DI _ (fun z=>(C z).re)
      (Eventually.of_forall (fun _=>rfl)) (Complex.reCLM.differentiableAt.comp y cd) i _ (same i)).trans (f1 i).1
  · exact (registered_chart_lift_reads_the_physical_scalar_differential h x I D DI _ (fun z=>(C z).im)
      (Eventually.of_forall (fun _=>rfl)) (Complex.imCLM.differentiableAt.comp y cd) i _ (same i)).trans (f1 i).2

#print axioms native_geometric_overlap_supplies_all_four_physical_Maxwell_rows
end
end EMClassification.Tod3.C30RSeatFlux