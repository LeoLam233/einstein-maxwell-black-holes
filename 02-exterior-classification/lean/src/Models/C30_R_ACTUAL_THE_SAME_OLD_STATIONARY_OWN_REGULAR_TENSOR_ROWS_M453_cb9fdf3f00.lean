import TOD2_C30R_ACTUAL_THE_STATIC_DEVELOPMENT_METRIC_IS_THE_UNDIVIDED_ORIGINAL_KILLING_QUOTIENT_AT_EVERY_PHYSICAL_POINT_BEFORE_ANY_END_CHART_M452

/-! A physical curve's development speed is computed in its original
spacetime, not on a graph selected afterwards. The regular near-zero
old metric gives bounded radial speed and vanishing angular speed. The
very same old Killing norm gives the lapse rate. No estimate divides
by the stationary norm, nor extends the horizontal clock to the end. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry MPCenters ConverseGlue StationaryRotation ChartCovariance
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_real_original_static_developing_speed_along_any_physical_curve_is_its_same_old_Killing_quotient_spacetime_square
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (u:OrbitSpace H.flow H.outside→ℝ)
    (F:MetricField M) (original:∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ C u F z)
    (Y:OrbitSpace H.flow H.outside→SpaceModel)
    (reg:∀q y,y∈(C.chart q).target→ContDiffAt ℝ ∞ (Y∘(C.chart q).symm) y ∧
      (actualNativeSpatialJacobian (Y∘(C.chart q).symm) y).transpose*actualNativeSpatialJacobian (Y∘(C.chart q).symm) y=
        Real.exp (u ((C.chart q).symm y))^2 • C.metric q y)
    (c:ℝ→M) (t:ℝ) (inD:c t∈H.outside) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let z:H.actualOutsideOpen:=⟨c t,inD⟩
    let q:=H.actualOrbitProjection z
    let T:=D.a⁻¹ • H.T z.val
    let V:TVec z.val:=(mfderiv RModel STModel c t) (1:ℝ)
    let y:=actualRecoveryExtendDOC H (0:SpaceModel) (Y∘H.actualOrbitProjection)∘c
    ContMDiff CutModel STModel ∞ σ →
    ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q →
    ContMDiffAt RModel STModel ∞ c t →
    ContDiffAt ℝ ∞ y t ∧ ‖deriv y t‖^2= -(H.g z.val T T)*H.g z.val V V+(H.g z.val T V)^2:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro z q T V y ss wc cs
  let E:=actualRecoveryExtendDOC H (0:SpaceModel) (Y∘H.actualOrbitProjection)
  let L:TVec z.val→L[ℝ]SpaceModel:=mfderiv STModel NativeSpaceModel E z.val
  obtain ⟨Cs,read⟩:=kn_actual_the_same_native_static_developing_map_measures_the_undivided_original_Killing_quotient_at_every_genuine_spacetime_event
    H D σ C u F original Y reg z ss wc
  refine ⟨contMDiffAt_iff_contDiffAt.mp (Cs.comp t cs),?_⟩
  have jet:deriv y t=L V:=by
    change fderiv ℝ (E∘c) t (1:ℝ)=_
    rw [←mfderiv_eq_fderiv,mfderiv_comp t (Cs.mdifferentiableAt (by simp)) (cs.mdifferentiableAt (by simp))]
    rfl
  rw [jet,EuclideanSpace.real_norm_sq_eq]
  simpa only [pow_two] using read V V

/-- Apply to the actual coefficient rows of the old reference, with
the angular vector already the derivative of the chosen spherical arc. -/
theorem kn_actual_the_undivided_static_quotient_gives_bounded_real_radial_speed_and_sqrt_radius_angular_speed_without_a_lower_killing_bound
    (r B f hrad brad hang bang Vrad Vang:ℝ)
    (r0:0≤r) (r1:r≤1) (B0:0≤B) (f0:0≤f)
    (kf:f≤B*r)
    (hh:hrad≤B ∧ hang≤B)
    (hb:|brad|≤B ∧ |bang|≤B*r)
    (V0:0≤Vrad ∧ 0≤Vang)
    (rv:Vrad^2=f*hrad+brad^2) (av:Vang^2=f*hang+bang^2) :
    Vrad≤2*B ∧ Vang≤(2*B)*Real.sqrt r:=by
  have br0:B*r≤B:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left r1 B0
  have k0:f≤B:=kf.trans br0
  have R:f*hrad≤B^2:=by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left hh.1 f0).trans (mul_le_mul_of_nonneg_right k0 B0)
  have K:f*hang≤B^2*r:=by
    have h: f*hang≤(B*r)*B:=(mul_le_mul_of_nonneg_left hh.2 f0).trans (mul_le_mul_of_nonneg_right kf B0)
    exact h.trans_eq (by ring)
  have B1:brad^2≤B^2:=by
    have zz:=mul_self_le_mul_self (abs_nonneg brad) hb.1
    simpa only [←pow_two, sq_abs] using zz
  have B2:bang^2≤B^2*r:=by
    have zz:bang^2≤(B*r)^2:=by
      simpa only [←pow_two,sq_abs] using mul_self_le_mul_self (abs_nonneg bang) hb.2
    have b:((B*r)^2:ℝ)≤B^2*r:=by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg r0 (sub_nonneg.mpr r1)]) (sq_nonneg B)
    exact zz.trans b
  have hr:Vrad^2≤(2*B)^2:=by nlinarith only [rv,R,B1,sq_nonneg B]
  have ha:Vang^2≤((2*B)*Real.sqrt r)^2:=by
    rw [mul_pow,Real.sq_sqrt r0]
    nlinarith only [av,K,B2,mul_nonneg (sq_nonneg B) r0]
  exact ⟨(sq_le_sq₀ V0.1 (by positivity)).mp hr,(sq_le_sq₀ V0.2 (by positivity)).mp ha⟩

theorem kn_actual_the_same_original_static_Killing_norm_controls_the_true_positive_lapse_even_though_both_tend_to_zero
    (N f:ℝ) (hn:0<N) (read:f=mpScale N*N^2) (sm:f≤1/4) :
    N≤2*Real.sqrt f := by
  have gp:0<1+N:=by positivity
  have nonnegative:0≤N/(1+N):=div_nonneg hn.le gp.le
  have eqf:f=(N/(1+N))^2:=by
    rw [read,div_pow]
    change ((1+N)^2)⁻¹*N^2=_
    rw [div_eq_mul_inv,mul_comm]
  have R:Real.sqrt f=N/(1+N):=by rw [eqf,Real.sqrt_sq nonnegative]
  have r0:0≤Real.sqrt f:=Real.sqrt_nonneg _
  have r1:Real.sqrt f≤1/2:=by
    have f0:0≤f:=by rw [eqf];exact sq_nonneg _
    apply (sq_le_sq₀ r0 (by norm_num : 0≤(1/2:ℝ))).mp
    rw [Real.sq_sqrt f0]
    convert sm using 1 <;> norm_num
  have k:Real.sqrt f*(1+N)=N:=(eq_div_iff gp.ne').mp R
  have t:Real.sqrt f*N≤(1/2)*N:=mul_le_mul_of_nonneg_right r1 hn.le
  nlinarith only [k,t]
end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_the_real_original_static_developing_speed_along_any_physical_curve_is_its_same_old_Killing_quotient_spacetime_square
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_undivided_static_quotient_gives_bounded_real_radial_speed_and_sqrt_radius_angular_speed_without_a_lower_killing_bound
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_original_static_Killing_norm_controls_the_true_positive_lapse_even_though_both_tend_to_zero
