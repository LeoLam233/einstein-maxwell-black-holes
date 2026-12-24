import C30RSeatSpin.OriginalPhysicalOneActualCorotatingFinalGraphReadsItsOwnPositiveCylinderLimitFromTheSameOriginalStaticModelR3
import C30RSeatSpin.OriginalPhysicalThePrescribedMovingAlphaAnnulusPaysItsOwnUniformFinalFluxAndCurvatureRowsR2

/-! Pay the four local inputs of the measured cylinder from one actual
fixed-alpha graph of one fixed final section. In particular the positive
Gram, both flux rows and the Killing shift use the same scaled event
and the same three physical graph columns. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic C30RSeatEnds StationaryRicci ChartCovariance
  StationaryTransform StationaryRotation Recovery KNConverse SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "W" => SpaceModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "D₀" => (Matrix Ix4 Ix4 ℝ × (E × ℂ))

variable {M S C : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace W S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
  [TopologicalSpace C] [ChartedSpace Y C] [IsManifold PC ∞ C]

local notation "Q" => OrbitSpace H.flow H.outside

set_option maxHeartbeats 2400000 in
theorem the_same_actual_fixed_alpha_final_height_and_original_ambient_receipt_pay_the_true_positive_Gram_and_both_flux_rows_and_scalar_on_its_entire_unit_slab
    (D : RestActualOriginalPhysicalEndReceipt H τ) (σ : Q→H.actualOutsideOpen) (phase : ℝ)
    (J : ℝ→ℝ×C→M) (Γ : C→ℝ) (Φ : C×ℝ→C) (i : C)
    (K Kplus : Set Y) (Kc : IsCompact K) (Kpc : IsCompact Kplus)
    (buffer : K⊆interior Kplus) (realChart : Kplus⊆(chartAt Y i).target)
    (s : ℝ→W→M) (η : ℝ→W→C) (v : ℝ→W→ℝ)
    (t : ℝ→E→E) (P₀ : E→D₀) (O : Set E) (Oo : IsOpen O) (P0c : ContinuousOn P₀ O)
    (B C : ℝ) (Bn : 0≤B) (Cn : 0≤C) :
    letI : ChartedSpace W Q := H.actualOrbitChartedSpace
    let χ := chartAt Y i
    let S₀ := originalNativeAllTimeRadiusAngle ⁻¹' (Icc (Real.exp (-1)/2) 2×ˢKplus)
    let W₀ := originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK)
    let r := actualEndFixedAlphaRadius
    let a := actualEndFixedAlphaDirection
    let A := fun p : ℝ×Y=>χ (Φ (χ.symm p.2,p.1))
    let z := fun n x=>originalChargedFixedAlphaPhaseLinear (v n x,r x,A (-(r x*v n x),a x))
    let z₀ := fun x : W=>originalChargedFixedAlphaPhaseLinear (0,originalCylinderAxisCL x)
    let write := fun n=>originalChargedScaledCorotatingEvent J i Γ Φ (Real.exp (-n))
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
    ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ →
    (∀x,Φ (x,0)=x) → (∀x u w,Φ (x,u+w)=Φ (Φ (x,u),w)) →
    S₀⊆O →
    (∀ᶠ n in atTop,∀x∈W₀,DifferentiableAt ℝ (v n) x) →
    TendstoUniformlyOn v (fun _=>0) atTop W₀ →
    TendstoUniformlyOn (fun n=>fderiv ℝ (v n)) (fun _=>0) atTop W₀ →
    TendstoUniformlyOn (fun n z=>(restMassActualNativeSpacetimeTensorPull (write n) H.g z,t n z,
      (1-knActualRawPhysicalMarkedErnst H D (write n z))/2)) P₀ atTop S₀ →
    (∀ᶠ n in atTop,∀x∈W₀,∀ᶠ y in 𝓝 x,(∃q,s n y=(σ q).val) ∧
      s n y=write n (originalChargedNativePhaseVector (v n y,r y,χ (η n y))) ∧
      Φ (η n y,r y*v n y)=χ.symm (a y)) →
    (∀ᶠ n in atTop,∀z∈S₀,
      let m := write n z
      let U := (1-knActualRawPhysicalMarkedErnst H D m)/2
      MDifferentiableAt NativeSpaceTimeModel STModel (write n) z ∧
      (mfderiv NativeSpaceTimeModel STModel (write n) z) (t n z)=α • H.T m ∧
      ‖t n z‖≤B ∧ (∀j k : Ix4,|restMassActualNativeSpacetimeTensorPull (write n) H.g z j k|≤B ∧
        |restMassActualNativeSpacetimeTensorPull (write n) H.F z j k|≤B ∧
        |restMassActualNativeSpacetimeTensorPull (write n) DF z j k|≤B ∧
        |restMassActualNativeSpacetimeTensorPull (write n) KR z j k|≤B ∧
        |restMassActualNativeSpacetimeTensorPull (write n) KI z j k|≤B) ∧
      ‖U‖≤B ∧ ‖knActualOriginalCoulombPotentialAt H D m‖≤B ∧ (1:ℝ)/4≤U.re ∧
      (1:ℝ)/2≤1+H.g m (α • H.T m) (α • H.T m)) →
    (∀ᶠ n in atTop,∀x∈W₀,|actualNativeFullScalarCurvature (h n) x|≤C) →
    (∀x∈W₀,∃(γ : Y→L[ℝ]Y→L[ℝ]ℝ) (γ₀ : ℝ) (drift y₀ : Y),
      0<γ₀ ∧ 0<r x ∧ (P₀ (z₀ x)).2.2≠0 ∧
      (∀u w: Y,γ u w=γ w u) ∧ (∀u : Y,u≠0→0<γ u u) ∧
      (P₀ (z₀ x)).2.1=originalChargedFixedAlphaPhaseLinear (0,0,y₀) ∧
      ∀j k : Ix4,(P₀ (z₀ x)).1 j k=actualNHDegenerateStaticTimeModel γ γ₀ (r x) drift
        (originalLinearPhaseReading (eAxis j)) (originalLinearPhaseReading (eAxis k))) →
    (∃h₀ : SpatialCov2,ContinuousOn h₀ W₀ ∧ (∀x∈W₀,0<(h₀ x).det) ∧ TendstoUniformlyOn h h₀ atTop W₀) ∧
    ∃L≥0,∀ᶠ n in atTop,∀x∈W₀,
      (∀j k : Ix3,|restMassActualNativeSpatialSectionPull (s n) (fun m=>(pair m).2) x j k|≤L ∧
        |restMassActualNativeSpatialSectionPull (s n) (fun m=>(pair m).1) x j k|≤L) ∧
      (∀j : Ix3,|g (s n x) (α • H.T (s n x))
        (mfderiv NativeSpaceModel STModel (s n) x (endUnitAxis j))|≤L) ∧
      |actualNativeFullScalarCurvature (h n) x|≤L := by
  letI : ChartedSpace W Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro χ S₀ W₀ r a A z z₀ write α H' reg o KR KI DF g pair h sec ss sm zero grp so ds v0 dv0 conv phys real sc model
  have K₀ : IsCompact W₀ := by
    have eq : (originalCylinderAxisCL.symm : ℝ×Y→W) '' (Icc (Real.exp (-1)) 1×ˢK)=W₀ := by
      ext x
      constructor
      · rintro ⟨u,hu,rfl⟩
        change originalCylinderAxisCL (originalCylinderAxisCL.symm u)∈Icc (Real.exp (-1)) 1×ˢK
        rwa [originalCylinderAxisCL.apply_symm_apply]
      · intro hx;exact ⟨originalCylinderAxisCL x,hx,originalCylinderAxisCL.symm_apply_apply x⟩
    rw [←eq]
    exact (isCompact_Icc.prod Kc).image originalCylinderAxisCL.symm.continuous
  let U := originalNativeAllTimeRadiusAngle ⁻¹' (Ioo (Real.exp (-1)/2) 2×ˢinterior Kplus)
  obtain ⟨_,_,Uo,sub,base⟩ := the_same_fixed_alpha_unit_slab_has_its_true_open_buffer_and_compact_physical_radius_angle_thresholds
    K Kplus Kpc buffer
  have chart (y:Y) (hy:y∈K) : y∈χ.target := realChart (interior_subset (buffer hy))
  have chartW (x:W) (hx:x∈W₀) : a x∈χ.target := chart (a x) hx.2
  obtain ⟨Uα,Uαo,Aα,atZero,AZ⟩ :=
    the_real_corotating_motion_in_one_fixed_original_angular_chart_has_a_smooth_open_native_recut_and_its_zero_time_is_identity i Φ sm zero
  have atK : ∀y∈K,(0,y)∈Uα := fun y hy=>(atZero y).mpr (chart y hy)
  have inside : ∀x∈W₀,(0,a x)∈Uα := fun x hx=>(atZero (a x)).mpr (chartW x hx)
  obtain ⟨zC,zT⟩ := the_same_scaled_final_graph_uniformly_approaches_its_own_fixed_alpha_zero_time_phase_in_the_true_native_room
    atTop W₀ K₀ A Uα Uαo Aα.continuousOn AZ inside v v0
  obtain ⟨G,Gu,_,small⟩ := lebesgue_number_of_compact_open (K₀.image_of_continuousOn zC) Uo
    (MapsTo.image_subset (show MapsTo z₀ W₀ U from base))
  have actual : ∀ᶠ n in atTop,∀x∈W₀,z n x∈S₀ := by
    filter_upwards [zT G Gu] with n hn
    exact fun x hx=>sub (small (z₀ x) ⟨x,hx,rfl⟩ (hn x hx))
  let c := fun p : W×ℝ=>(-(r p.1*p.2),a p.1)
  let OpenMove := c ⁻¹' Uα
  have cc : Continuous c := (((r.continuous.comp continuous_fst).mul continuous_snd).neg).prodMk
    (a.continuous.comp continuous_fst)
  have Cm : ContinuousOn (fun x:W=>(x,(0:ℝ))) W₀ := (continuous_id.prodMk continuous_const).continuousOn
  have seed : MapsTo (fun x:W=>(x,(0:ℝ))) W₀ OpenMove := by
    intro x hx;change (-(r x*0),a x)∈Uα; simpa only [mul_zero,neg_zero] using inside x hx
  have idc : TendstoUniformlyOn (fun _ : ℝ=>(id : W→W)) id atTop W₀ :=
    fun E hE=>Filter.Eventually.of_forall (fun _ _ _=>refl_mem_uniformity hE)
  have vc : TendstoUniformlyOn (fun n x=>(x,v n x)) (fun x:W=>(x,(0:ℝ))) atTop W₀ :=
    fun Ent hEnt=>tendsto_diag.eventually ((idc.prodMk v0) Ent hEnt)
  obtain ⟨V,Vu,_,Vx⟩ := lebesgue_number_of_compact_open (K₀.image_of_continuousOn Cm)
    (Uαo.preimage cc) (MapsTo.image_subset seed)
  have move : ∀ᶠ n in atTop,∀x∈W₀,(-(r x*v n x),a x)∈Uα := by
    filter_upwards [vc V Vu] with n hn
    exact fun x hx=>Vx (x,0) ⟨x,hx,rfl⟩ (hn x hx)
  have exactGeom : ∀ᶠ n in atTop,∀x∈W₀,
      MDifferentiableAt NativeSpaceTimeModel STModel (write n) (z n x) ∧
      MDifferentiableAt NativeSpaceModel STModel (s n) x ∧
      write n (z n x)=s n x ∧
      (∀j : Ix3,(mfderiv NativeSpaceTimeModel STModel (write n) (z n x)) ((fderiv ℝ (z n) x) (endUnitAxis j))=
        (mfderiv NativeSpaceModel STModel (s n) x) (endUnitAxis j)) := by
    filter_upwards [phys,actual,move,ds,real] with n reg visits near deriv price
    intro x hx
    have p := price (z n x) (visits x hx)
    have bd := (Aα.contDiffAt (Uαo.mem_nhds (near x hx))).differentiableAt (by simp)
    have cols := the_fixed_final_graph_alpha_coordinates_give_the_actual_three_columns_of_its_same_dilated_original_Hodge_room
      J Γ Φ (Real.exp (-n)) i i (s n) (η n) (v n) x grp zero
      ((reg x hx).mono (fun _ h=>h.2)) (deriv x hx) bd p.1
    exact ⟨p.1,cols.2.1,cols.1,fun j=>(cols.2.2 j).1⟩
  have payGram : ∀ᶠ n in atTop,∀x∈W₀,DifferentiableAt ℝ (v n) x ∧
      MDifferentiableAt NativeSpaceTimeModel STModel (write n) (z n x) ∧
      (mfderiv NativeSpaceTimeModel STModel (write n) (z n x)) (t n (z n x))=α • H.T (write n (z n x)) ∧
      (1:ℝ)/2≤1+H.g (s n x) (α • H.T (s n x)) (α • H.T (s n x)) ∧
      (1-knActualRawPhysicalMarkedErnst H D (s n x))/2≠0 ∧
      ∀ᶠ y in 𝓝 x,(∃q,s n y=(σ q).val) ∧
        s n y=write n (originalChargedNativePhaseVector (v n y,r y,χ (η n y))) ∧
        Φ (η n y,r y*v n y)=χ.symm (a y) := by
    filter_upwards [exactGeom,actual,ds,real,phys] with n et visits vd fields reg
    intro x hx
    have written := et x hx
    obtain ⟨_,wt,_,_,_,_,ur,q⟩:=fields (z n x) (visits x hx)
    rw [written.2.2.1] at ur q
    have nz : (1-knActualRawPhysicalMarkedErnst H D (s n x))/2≠0 := by
      intro u;rw [u,Complex.zero_re] at ur;norm_num at ur
    exact ⟨vd x hx,written.1,wt,q,nz,reg x hx⟩
  have pU := P0c.mono (sub.trans so)
  obtain ⟨_,hc,hp,hl⟩ :=
    the_same_prescribed_final_section_on_its_true_fixed_alpha_graph_has_the_positive_cylinder_Gram_of_its_actual_original_corotating_model
      atTop W₀ K₀ D σ J Γ Φ i (fun s : ℝ=>Real.exp (-s)) s η v t P₀ S₀ U Uo sub pU
      sec ss sm zero grp chartW base v0 dv0 conv payGram model
  refine ⟨⟨_,hc,hp,hl⟩,?_⟩
  refine the_actual_fixed_alpha_final_cylinder_uses_only_the_same_buffered_original_four_axis_physical_prices_for_both_flux_rows_and_the_intrinsic_curvature
    atTop K Kplus Kc Kpc buffer D σ phase A Uα Uαo Aα AZ atK v s write t B C Bn Cn sec ss ds v0 dv0 ?_
    (real.mono (fun _ H z hz=>(H z hz).2)) sc
  filter_upwards [exactGeom,phys] with n ge ph
  intro x hx
  exact ⟨(ge x hx).2.1,(ge x hx).2.2.1,(ge x hx).2.2.2,(ph x hx).mono (fun _ u=>u.1)⟩

#print axioms the_same_actual_fixed_alpha_final_height_and_original_ambient_receipt_pay_the_true_positive_Gram_and_both_flux_rows_and_scalar_on_its_entire_unit_slab

end
end EMClassification.Tod3.C30RSeatFlux
