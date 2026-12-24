import C30RSeatSpin.OriginalPhysicalTheSameMovingFixedAlphaFinalGraphSamplesItsOwnUniformOriginalSpacetimeFieldLimitsR2
import C30RSeatSpin.OriginalPhysicalTheFourAxisPricesOfTheSameScaledMetricFaradayAndCorrectedKomarGiveTheNativeFinalFluxBudgetR2
import integration_tod3.SpinActualNativeFullScalarCurvature

/-! The written physical bounds hold in the old launch chart on a
buffered annulus for all time. The true alpha recut lets them be used
at the moving final graph events without reselecting a charge, a
Hodge hand, an angular label or a Killing field. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic C30RSeatEnds StationaryRicci ChartCovariance
  StationaryTransform StationaryRotation Recovery KNConverse SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "W" => SpaceModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)

def originalNativeAllTimeRadiusAngle (z : E) : ℝ×Y :=
  (axisRead 1 z,chargedGaussianAngleProjection z)

theorem the_same_fixed_alpha_unit_slab_has_its_true_open_buffer_and_compact_physical_radius_angle_thresholds
    (K Kplus : Set Y) (kc : IsCompact Kplus) (buffer : K⊆interior Kplus) :
    let A := originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK)
    let z₀ := fun x : W=>originalChargedFixedAlphaPhaseLinear (0,originalCylinderAxisCL x)
    let C := Icc (Real.exp (-1)/2) 2×ˢKplus
    let U := originalNativeAllTimeRadiusAngle ⁻¹' (Ioo (Real.exp (-1)/2) 2×ˢinterior Kplus)
    IsCompact C ∧ C⊆Ioi (0:ℝ)×ˢKplus ∧ IsOpen U ∧ U⊆originalNativeAllTimeRadiusAngle ⁻¹' C ∧ MapsTo z₀ A U := by
  intro A z₀ C U
  have p : 0<Real.exp (-1) := Real.exp_pos _
  have proj : Continuous originalNativeAllTimeRadiusAngle := by
    have cy : Continuous (fun z : E=>(z 2,z 3)) :=
      ((axisRead (2:Ix4)).continuous).prodMk ((axisRead (3:Ix4)).continuous)
    exact (axisRead (1:Ix4)).continuous.prodMk cy
  refine ⟨isCompact_Icc.prod kc,?_,(isOpen_Ioo.prod isOpen_interior).preimage proj,?_,?_⟩
  · intro y hy
    exact ⟨(show 0<Real.exp (-1)/2 by positivity).trans_le hy.1.1,hy.2⟩
  · intro z hz
    exact ⟨⟨hz.1.1.le,hz.1.2.le⟩,interior_subset hz.2⟩
  · intro x hx
    change originalCylinderAxisCL x∈Icc (Real.exp (-1)) 1×ˢK at hx
    have read : originalNativeAllTimeRadiusAngle (z₀ x)=originalCylinderAxisCL x :=
      congrArg Prod.snd (actualOriginalFixedAlphaPhaseEquiv.symm_apply_apply (0,originalCylinderAxisCL x))
    change originalNativeAllTimeRadiusAngle (z₀ x)∈Ioo (Real.exp (-1)/2) 2×ˢinterior Kplus
    rw [read]
    exact ⟨⟨(show Real.exp (-1)/2<Real.exp (-1) by linarith).trans_le hx.1.1,hx.1.2.trans_lt (by norm_num)⟩,
      buffer hx.2⟩

private theorem norm_of_one_original_constant_duality_factor (phase : ℝ) :
    ‖Complex.mk (Real.cos phase) (Real.sin phase)‖=1 := by
  have one : Complex.normSq (Complex.mk (Real.cos phase) (Real.sin phase))=1 := by
    simpa only [Complex.normSq_apply,pow_two] using Real.cos_sq_add_sin_sq phase
  rw [Complex.norm_def,one,Real.sqrt_one]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace W S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

local notation "Q" => OrbitSpace H.flow H.outside

set_option maxHeartbeats 1200000 in
theorem the_actual_fixed_alpha_final_cylinder_uses_only_the_same_buffered_original_four_axis_physical_prices_for_both_flux_rows_and_the_intrinsic_curvature
    {I : Type*} (l : Filter I) (K Kplus : Set Y) (Kc : IsCompact K)
    (Kpc : IsCompact Kplus) (Kpp : K⊆interior Kplus)
    (D : RestActualOriginalPhysicalEndReceipt H τ) (σ : Q→H.actualOutsideOpen) (phase : ℝ)
    (A : (ℝ×Y)→Y) (O : Set (ℝ×Y)) (Oo : IsOpen O) (Ao : ContDiffOn ℝ ∞ A O)
    (zero : ∀a : Y,(0,a)∈O→A (0,a)=a) (Ka : ∀a∈K,(0,a)∈O)
    (v : I→W→ℝ) (s : I→W→M) (write : I→E→M) (t : I→E→E) (B C : ℝ) (Bn : 0≤B) (Cn : 0≤C) :
    letI : ChartedSpace W Q := H.actualOrbitChartedSpace
    let W₀ := originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK)
    let S₀ := originalNativeAllTimeRadiusAngle ⁻¹' (Icc (Real.exp (-1)/2) 2×ˢKplus)
    let z := fun n (x : W)=>originalChargedFixedAlphaPhaseLinear (v n x,actualEndFixedAlphaRadius x,
      A (-(actualEndFixedAlphaRadius x*v n x),actualEndFixedAlphaDirection x))
    let V := fun n (x : W) (j : Ix3)=>fderiv ℝ (z n) x (endUnitAxis j)
    let α := D.a⁻¹
    let H' := knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg : H'.outside=H.outside :=
      kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let o := knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let KR := knActualPhysicalCorrectedRealTwo H' o (fun m=>α*D.electric m) (fun m=>α*D.magnetic m)
    let KI := actualCorrectedTwistTwo H' o (fun m=>α*D.electric m) (fun m=>α*D.magnetic m)
    let DF := actualOrientedDual D.orientation H.g H.F
    let g := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let pair := knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ phase
    let h := fun n=>restMassActualNativeSpatialSectionPull (s n) g
    (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ →
    (∀ᶠ n in l,∀x∈W₀,DifferentiableAt ℝ (v n) x) →
    TendstoUniformlyOn v (fun _=>0) l W₀ →
    TendstoUniformlyOn (fun n=>fderiv ℝ (v n)) (fun _=>0) l W₀ →
    (∀ᶠ n in l,∀x∈W₀,MDifferentiableAt NativeSpaceModel STModel (s n) x ∧
      write n (z n x)=s n x ∧
      (∀j : Ix3,(mfderiv NativeSpaceTimeModel STModel (write n) (z n x)) (V n x j)=
        (mfderiv NativeSpaceModel STModel (s n) x) (endUnitAxis j)) ∧
      ∀ᶠ a in 𝓝 x,∃q,s n a=(σ q).val) →
    (∀ᶠ n in l,∀z∈S₀,
      let m := write n z
      let U := (1-knActualRawPhysicalMarkedErnst H D m)/2
      (mfderiv NativeSpaceTimeModel STModel (write n) z) (t n z)=α • H.T m ∧
      ‖t n z‖≤B ∧ (∀j k : Ix4,|restMassActualNativeSpacetimeTensorPull (write n) H.g z j k|≤B ∧
        |restMassActualNativeSpacetimeTensorPull (write n) H.F z j k|≤B ∧
        |restMassActualNativeSpacetimeTensorPull (write n) DF z j k|≤B ∧
        |restMassActualNativeSpacetimeTensorPull (write n) KR z j k|≤B ∧
        |restMassActualNativeSpacetimeTensorPull (write n) KI z j k|≤B) ∧
      ‖U‖≤B ∧ ‖knActualOriginalCoulombPotentialAt H D m‖≤B ∧ (1:ℝ)/4≤U.re ∧
      (1:ℝ)/2≤1+H.g m (α • H.T m) (α • H.T m)) →
    (∀ᶠ n in l,∀x∈W₀,|actualNativeFullScalarCurvature (h n) x|≤C) →
    ∃L≥0,∀ᶠ n in l,∀x∈W₀,
      (∀j k : Ix3,|restMassActualNativeSpatialSectionPull (s n) (fun m=>(pair m).2) x j k|≤L ∧
        |restMassActualNativeSpatialSectionPull (s n) (fun m=>(pair m).1) x j k|≤L) ∧
      (∀j : Ix3,|g (s n x) (α • H.T (s n x))
        (mfderiv NativeSpaceModel STModel (s n) x (endUnitAxis j))|≤L) ∧
      |actualNativeFullScalarCurvature (h n) x|≤L := by
  letI : ChartedSpace W Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro W₀ S₀ z V α H' reg o KR KI DF g pair h sec ss ds vc dc geom prices scalar
  have K₀ : IsCompact W₀ := by
    change IsCompact (originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK))
    have eq : (originalCylinderAxisCL.symm : ℝ×Y→W) '' (Icc (Real.exp (-1)) 1×ˢK)=
        originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK) := by
      ext x
      constructor
      · rintro ⟨u,hu,rfl⟩
        change originalCylinderAxisCL (originalCylinderAxisCL.symm u) ∈ Icc (Real.exp (-1)) 1×ˢK
        rwa [originalCylinderAxisCL.apply_symm_apply]
      · intro hx
        exact ⟨originalCylinderAxisCL x,hx,originalCylinderAxisCL.symm_apply_apply x⟩
    rw [←eq]
    exact (isCompact_Icc.prod Kc).image originalCylinderAxisCL.symm.continuous
  have inside : ∀x∈W₀,(0,actualEndFixedAlphaDirection x)∈O :=
    fun x hx=>Ka _ hx.2
  let z₀ := fun x : W=>originalChargedFixedAlphaPhaseLinear (0,originalCylinderAxisCL x)
  obtain ⟨c₀,zc⟩ :=
    the_same_scaled_final_graph_uniformly_approaches_its_own_fixed_alpha_zero_time_phase_in_the_true_native_room
      l W₀ K₀ A O Oo Ao.continuousOn zero inside v vc
  obtain ⟨_,_,Uo,sub,mem⟩ :=
    the_same_fixed_alpha_unit_slab_has_its_true_open_buffer_and_compact_physical_radius_angle_thresholds K Kplus Kpc Kpp
  let U := originalNativeAllTimeRadiusAngle ⁻¹' (Ioo (Real.exp (-1)/2) 2×ˢinterior Kplus)
  obtain ⟨e,eu,_,small⟩ := lebesgue_number_of_compact_open (K₀.image_of_continuousOn c₀)
    Uo (MapsTo.image_subset (show MapsTo z₀ W₀ U from mem))
  have visit : ∀ᶠ n in l,∀x∈W₀,z n x∈S₀ := by
    filter_upwards [zc e eu] with n hn
    exact fun x hx=>sub (small (z₀ x) ⟨x,hx,rfl⟩ (hn x hx))
  let V₀ := fun j : Ix3=>originalChargedFixedAlphaPhaseLinear (0,originalCylinderAxisCL (endUnitAxis j))
  have vC : TendstoUniformlyOn V (fun _=>V₀) l W₀ :=
    the_same_fixed_alpha_scaled_height_and_native_first_jet_give_the_true_uniform_zero_time_spatial_column_limit_on_the_original_compact_annulus
      l W₀ K₀ A O Oo Ao zero inside v ds vc dc
  let N := 1+∑j : Ix3,‖V₀ j‖
  have normV : ∀ᶠ n in l,∀x∈W₀,∀j : Ix3,‖V n x j‖≤N := by
    have h := Metric.tendstoUniformlyOn_iff.mp vC 1 zero_lt_one
    filter_upwards [h] with n hn
    intro x hx j
    have r := (dist_pi_lt_iff zero_lt_one).mp (hn x hx) j
    rw [dist_comm,dist_eq_norm] at r
    have sm : ‖V₀ j‖≤∑k : Ix3,‖V₀ k‖ :=
      Finset.single_le_sum (f:=fun k : Ix3=>‖V₀ k‖) (fun k _=>norm_nonneg _) (Finset.mem_univ j)
    calc
      _=‖(V n x j - V₀ j)+V₀ j‖ := by rw [sub_add_cancel]
      _≤‖V n x j - V₀ j‖+‖V₀ j‖ := norm_add_le _ _
      _≤N := add_le_add r.le sm
  let L₀ := max B N
  let out := nativeEndHorizontalFluxBudget (32*L₀)
  let L := max out C
  have l0 : 0≤L₀ := Bn.trans (le_max_left _ _)
  have bl : B≤L₀ := le_max_left _ _
  refine ⟨L,Cn.trans (le_max_right _ _),?_⟩
  filter_upwards [geom,prices,visit,normV,scalar] with n geo price vis jn sc
  intro x hx
  obtain ⟨sm,eq,cols,phys⟩ := geo x hx
  obtain ⟨tJ,tb,axes,UB,ph,ur,q⟩ := price (z n x) (vis x hx)
  rw [eq] at tJ UB ph ur q
  have ph' : ‖Complex.mk (Real.cos phase) (Real.sin phase)*knActualOriginalCoulombPotentialAt H D (s n x)‖≤L₀ := by
    rw [norm_mul,norm_of_one_original_constant_duality_factor,one_mul]
    exact ph.trans bl
  obtain ⟨flux,shift⟩ :=
    the_actual_scaled_original_four_axis_slots_of_the_genuine_metric_Faraday_Hodge_and_corrected_Komar_pay_the_two_final_flux_rows_and_shift
      D σ phase (s n) x (write n) (z n x) (t n (z n x)) (V n x) L₀ l0 sec ss sm phys eq
      tJ cols (tb.trans bl) (fun j=>(jn x hx j).trans (le_max_right _ _))
      (fun j k=>⟨(axes j k).1.trans bl,(axes j k).2.1.trans bl,(axes j k).2.2.1.trans bl,
        (axes j k).2.2.2.1.trans bl,(axes j k).2.2.2.2.trans bl⟩)
      (UB.trans bl) ph' ur q
  have add : out≤L := le_max_left _ _
  exact ⟨fun j k=>⟨(flux j k).1.trans add,(flux j k).2.trans add⟩,
    fun j=>(shift j).trans add,(sc x hx).trans (le_max_right _ _)⟩

#print axioms the_same_fixed_alpha_unit_slab_has_its_true_open_buffer_and_compact_physical_radius_angle_thresholds
#print axioms the_actual_fixed_alpha_final_cylinder_uses_only_the_same_buffered_original_four_axis_physical_prices_for_both_flux_rows_and_the_intrinsic_curvature

end
end EMClassification.Tod3.C30RSeatFlux
