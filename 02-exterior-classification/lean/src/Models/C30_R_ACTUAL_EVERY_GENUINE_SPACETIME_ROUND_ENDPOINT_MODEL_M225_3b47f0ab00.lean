import TOD2_C30R_ACTUAL_THE_SAME_TWO_ORIGINAL_SECTIONS_AND_ZERO_DIRAC_ROWS_RECOVER_THE_FULL_UNPHASED_METRIC_MAXWELL_AND_ITS_HODGE_AND_GIVE_THE_ACTUAL_H0528E0F0FD_M213

/-! One single zero magnetic measurement in each real Dirac orbit forces the
real second transformed Maxwell field to have zero restriction on whole
stationary slices in every registered room. We exhibit a positive genuine
affine cell, with its own original Ernst equations, rather than assuming that
the frame chosen at one event realizes the zero cost at nearby events. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 ChartCovariance RestHarmonic SpinEnd SpinClifford PairedGeometry SwitchedFlux StationaryRotation StationaryRicci StationaryTransform KNConverse
open EMClassification.PairedFlux
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5600000
local notation "E" => SpaceTimeModel

private theorem actual_Ernst_sources_on_smaller_affine_cell {Ω:Set E} {g:Cov2} {Er Φ:E→ℂ} {F K:E→Two}
    (P:ActualOriginalRotationChart Ω g Er Φ F K) (x:SpaceModel) (r:ℝ) (hr:0<r)
    (sub:actualAffineTimeCell x r⊆Ω):ActualOriginalRotationChart (actualAffineTimeCell x r) g Er Φ F K:=by
  obtain ⟨op,cv,_,anc,project⟩:=actual_affineTimeCell_geometry x r hr
  let R:=P.ernst
  refine {
    ernst := {
      isOpen := op
      convex := cv
      anchor := anc
      project := project
      ernstSmooth := R.ernstSmooth.mono sub
      Hsmooth := fun i j=>(R.Hsmooth i j).mono sub
      ernstStationary := fun t y hy ht=>R.ernstStationary t y (sub hy) (sub ht)
      Hstationary := fun i j t y hy ht=>R.Hstationary i j t y (sub hy) (sub ht)
      frame := fun y hy=>R.frame y (sub hy)
      Hskew := fun y hy=>R.Hskew y (sub hy)
      Hdual := fun y hy=>R.Hdual y (sub hy)
      Hclosed := fun y hy=>R.Hclosed y (sub hy)
      Hcontract := fun y hy=>R.Hcontract y (sub hy) }
    gSmooth := fun i j=>(P.gSmooth i j).mono sub
    gStationary := fun i j t y hy ht=>P.gStationary i j t y (sub hy) (sub ht)
    gSymm := P.gSymm
    gNeg := fun y hy=>P.gNeg y (sub hy)
    phiSmooth := P.phiSmooth.mono sub
    FSmooth := fun i j=>(P.FSmooth i j).mono sub
    Fskew := fun y hy=>P.Fskew y (sub hy)
    Fdual := fun y hy=>P.Fdual y (sub hy)
    Fclosed := fun y hy=>P.Fclosed y (sub hy)
    Fcontract := fun y hy=>P.Fcontract y (sub hy)
    fErnst := fun y hy=>P.fErnst y (sub hy)
    correctedKilling := fun y hy=>P.correctedKilling y (sub hy)
    Einstein := fun y hy=>P.Einstein y (sub hy) }

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_same_original_zero_Dirac_book_places_both_complete_native_Maxwell_fields_on_each_true_spacetime_cell_with_the_first_field_zero_and_the_second_pure_electric_on_every_time_slice
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (os:∀q,H.actualOrbitProjection (σo q)=q) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (orient:KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C)
    (θ:ℝ) (slots:OrbitSpace H.flow H.outside→ActualPairSlot) (K₀:OrbitSpace H.flow H.outside→M3)
    (E₁ X db:OrbitSpace H.flow H.outside→V3) (b₀:OrbitSpace H.flow H.outside→ℝ)
    (source:∀q,KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q (slots q) (K₀ q) (E₁ q) (X q) (db q) (b₀ q))
    (zero:∀q,(slots q).E₁=0 ∧ (slots q).B₁=0 ∧ (slots q).magnetic=0):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let α:=D.a⁻¹
    let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
    let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
    let _o:=knActualOrientationOnIdenticalOriginalRegion reg D.orientation
    let a:=fun x:M=>α*D.electric x
    let b:=fun x:M=>α*D.magnetic x
    let T:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target) →
    ∀q:OrbitSpace H.flow H.outside,
      let e:=C.chart q
      let pt:H'.outside:=⟨(σ q).val,reg.symm ▸ (σ q).property⟩
      let s:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
      let Er:=knActualRawPhysicalMarkedErnst H D ∘ s
      let U:=originalU Er
      let F:=actualRecoveryNativeOriginalComplexTensor s T (actualOrientedDual D.orientation H.g T)
      ∀P:ActualAffinePhysicalBox H' pt,P.q=e q → (∀z,(P.read z).val=s z) →
        let Φ:=fun z:E=>Complex.mk (Real.cos θ) (Real.sin θ)*P.originalPhi a b z
        let K:=P.originalCorrected a b
        let B:=registeredAngleSecond U K (fun _=>actualRecoveryNativeGaugeFromOldMetric P.metric (registeredAngleD U (Real.pi/2))) (Real.pi/2)
        let A:=registeredAngleFirst U Φ F K (fun _=>actualRecoveryNativeGaugeFromOldMetric P.metric (registeredAngleD U (Real.pi/2))) (Real.pi/2)
        ∃r:ℝ,0<r ∧ r≤P.radius ∧ Metric.ball (e q) r⊆e.target ∧
          actualAffineTimeCell (e q) r⊆P.dom ∧ ActualOriginalRotationChart (actualAffineTimeCell (e q) r) P.metric Er Φ F K ∧
          ∀y∈actualAffineTimeCell (e q) r,0<1+P.metric y 0 0 ∧ (∀i j:Ix3,readRealTwo B y i.succ j.succ=0) ∧ A y=0:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro α H' reg o a b T ss ce ci q e pt s Er U F P pq pr Φ K B A
  have eqs:(fun z:E=>(P.read z).val)=s:=funext pr
  have proper:=kn_actual_the_Hodge_positive_center_mark_of_one_genuine_orbit_atlas_transports_the_same_orientation_to_every_point_of_every_registered_original_affine_room_with_that_chart_and_physical_clock H D σ C orient q P pq pr
  have old:=kn_actual_every_given_oriented_ADM_source_box_owns_the_literal_original_rank_transform_equations_for_its_actual_phased_Faraday_Hodge_and_registered_gravitational_potential H D θ pt P proper
  let g:=restMassActualNativeSpacetimeTensorPull s H.g
  have gram(y:E)(hy:y∈P.dom):P.metric y=g y:=by simpa only [eqs] using old.1 y hy
  have src:ActualOriginalRotationChart P.dom P.metric Er Φ F K:=by simpa only [eqs] using old.2
  obtain ⟨r₀,rp,ball⟩:=Metric.isOpen_iff.mp e.open_target _ (e.map_source (C.memSource q))
  let r:=min r₀ P.radius
  have rpos:0<r:=lt_min rp P.radius_pos
  have rle:r≤P.radius:=min_le_right _ _
  have bt:Metric.ball (e q) r⊆e.target:=fun _ hy=>ball ((Metric.ball_subset_ball (min_le_left r₀ P.radius)) hy)
  have sub:actualAffineTimeCell (e q) r⊆P.dom:=by
    intro y hy
    change (actualAxisRepack y).1∈Ioo (-r) r ∧ (actualAxisRepack y).2∈Metric.ball (e q) r at hy
    change (actualAxisRepack y).1∈Ioo (-P.radius) P.radius ∧ (actualAxisRepack y).2∈Metric.ball P.q P.radius
    exact ⟨⟨lt_of_le_of_lt (neg_le_neg rle) hy.1.1,lt_of_lt_of_le hy.1.2 rle⟩,pq.symm ▸ ((Metric.ball_subset_ball rle) hy.2)⟩
  refine ⟨r,rpos,rle,bt,sub,actual_Ernst_sources_on_smaller_affine_cell src (e q) r rpos sub,?_⟩
  intro y hy
  have inside:=sub hy
  have yt:restActualGraphProjection y∈e.target:=bt hy.2
  have dom:s y∈H.outside:= (pr y) ▸ (reg ▸ (P.read y).property)
  have raw:=kn_actual_the_true_lapse_strictly_below_one_on_one_stationary_section_pays_the_projective_gap_the_positive_Ernst_real_part_and_all_interpolating_denominators_everywhere_inside_the_original_DOC H D σo os n un la (s y) dom
  have tt:P.metric y 0 0=α^2*H.g (s y) (H.T (s y)) (H.T (s y)):=by
    rw [kn_actual_every_true_affine_stationary_box_reads_the_exact_original_stationary_norm_as_its_time_time_entry H' P y inside]
    rw [pr y]
    change H.g (s y) (α • H.T (s y)) (α • H.T (s y))=α^2*H.g (s y) (H.T (s y)) (H.T (s y))
    rw [(H.g (s y) (α • H.T (s y))).map_smul,(H.g (s y)).map_smul]
    change α*(α*H.g (s y) (H.T (s y)) (H.T (s y)))=_
    ring
  have safe:0<1+P.metric y 0 0:=by rw [tt];simpa only [α,sub_neg_eq_add] using raw.1
  have good:1+g y 0 0≠0:=by rw [←gram y inside];exact safe.ne'
  have nz:U y≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator P.dom P.metric Er Φ F K src y inside safe
  let Kp:=actualRecoveryNativeOriginalComplexTensor s (knActualPhysicalCorrectedRealTwo H' o a b) (actualCorrectedTwistTwo H' o a b)
  have Ky:K y=Kp y:=by simpa only [eqs] using kn_actual_every_true_Hodge_oriented_stationary_box_reads_one_actual_corrected_Killing_two_form_and_its_real_twist_on_the_very_same_original_four_tangent_columns P o proper a b y inside
  let L:E→L[ℝ]E:=mfderiv NativeSpaceTimeModel STModel s y
  let clk:=actualRecoveryOriginalSectionClock H D σ
  let dt:E→L[ℝ]ℝ:=mfderiv STModel RModel clk (s y)
  let p:=fun x:M=> -(knActualReducedErnstValueAt (knActualRawPhysicalMarkedErnst H D x)).re
  let dp:E→L[ℝ]ℝ:=mfderiv STModel RModel p (s y)
  let field:=knActualGlobalOriginalHorizontalSecondFieldAt H D σ
  have eq:=kn_actual_the_second_physical_Field_and_its_companion_built_globally_from_the_original_Killing_tensor_are_the_literal_registered_second_field_on_every_actual_chart_of_the_same_normalized_section H D σ e y ss (ci q) yt good nz
  have clock(v:E):dt (L v)=v 0:=(kn_actual_every_actual_sheared_Killing_section_chart_on_its_whole_target_reads_its_true_physical_clock_and_all_four_jets_without_a_preferred_chart_label H D σ e y ss (ci q) yt).2.2 v
  let F₁:=knActualGlobalOriginalHorizontalFirstFieldAt H D σ θ
  obtain ⟨zr,zi,wedge,_⟩:=kn_actual_the_one_chosen_zero_Dirac_electric_magnetic_and_second_magnetic_readings_on_each_original_orbit_give_the_two_true_electromagnetic_fields_F1_zero_and_F2_the_negative_clock_wedge_the_radial_potential_throughout_the_entire_DOC_without_a_zero_shift_or_any_independent_tetrad H D σo σ os sec n un la C orient θ slots K₀ E₁ X db b₀ source zero ss ce ci (s y) dom
  let δ:=registeredAngleD U (Real.pi/2)
  have gw:actualRecoveryNativeGaugeFromOldMetric P.metric δ y=actualRecoveryNativeGaugeFromOldMetric g δ y:=by
    unfold actualRecoveryNativeGaugeFromOldMetric
    rw [gram y inside]
  have nativeB:B y=registeredAngleSecond U Kp (fun _=>actualRecoveryNativeGaugeFromOldMetric g δ) (Real.pi/2) y:=by
    change registeredAngleSecond U K (fun _=>actualRecoveryNativeGaugeFromOldMetric P.metric δ) (Real.pi/2) y=_
    simp only [registeredAngleSecond,rankScaledField,rankUnscaledField,gw,Ky]
  let c:=Complex.mk (Real.cos θ) (Real.sin θ)
  have fy:Φ y=c*knActualOriginalCoulombPotentialAt H D (s y):=by
    change c*Complex.mk (a (P.read y).val) (b (P.read y).val)=_
    rw [pr y];rfl
  have nativeA:A y=registeredAngleFirst U (fun z=>c*knActualOriginalCoulombPotentialAt H D (s z)) F Kp (fun _=>actualRecoveryNativeGaugeFromOldMetric g δ) (Real.pi/2) y:=by
    change registeredAngleFirst U Φ F K (fun _=>actualRecoveryNativeGaugeFromOldMetric P.metric δ) (Real.pi/2) y=_
    simp only [registeredAngleFirst,rankScaledField,rankUnscaledField,gw,fy,Ky]
  have eqA:=kn_actual_the_entire_first_native_Maxwell_field_is_the_pull_of_one_global_genuine_spacetime_form_constructed_from_its_true_angular_phase_and_the_same_transformed_second_field_before_any_bracket_or_spin_vanishes H D σ e θ y ss (ci q) yt good nz
  have physicalZero:actualRecoveryNativeOriginalComplexTensor s (fun v=>(F₁ v).1) (fun v=>(F₁ v).2) y=0:=by
    funext i j
    apply Complex.ext
    · change (F₁ (s y)).1 _ _=0
      rw [zr]
      rfl
    · change (F₁ (s y)).2 _ _=0
      rw [zi]
      rfl
  refine ⟨safe,?_,nativeA.trans (eqA.symm.trans physicalZero)⟩
  intro i j
  have col:(field (s y)).1 (L (eAxis i.succ)) (L (eAxis j.succ))=(B y i.succ j.succ).re:=
    (congrArg Complex.re (congrFun (congrFun eq i.succ) j.succ)).trans (congrArg (fun r:Two=>(r i.succ j.succ).re) nativeB.symm)
  have wh(u v:E):(field (s y)).1 u v=dp u*dt v-dt u*dp v:=wedge u v
  change (B y i.succ j.succ).re=0
  rw [←col,wh,clock,clock]
  simp [eAxis,Pi.single_apply,(Fin.succ_ne_zero i).symm,(Fin.succ_ne_zero j).symm]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_original_zero_Dirac_book_places_both_complete_native_Maxwell_fields_on_each_true_spacetime_cell_with_the_first_field_zero_and_the_second_pure_electric_on_every_time_slice
