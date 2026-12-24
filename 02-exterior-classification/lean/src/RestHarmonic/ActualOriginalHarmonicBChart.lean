import integration_tod3.RestActualOriginalPhysicalEndReceipt
import integration_tod3.RestActualOriginalHarmonicSpatialMaps
import DOC_ACTUAL_CUT_PROJECTION_TRANSVERSE_R2
import integration_tod3.RestActualOriginalPhysicalOrbitCutoff

/-! The physical harmonic chart on the original orbit quotient,
not merely a written chart in four flat formal coordinates. Both
directions are smooth and the rebased DOC section reads the same
actual marked slice in this chart. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def restMassActualHarmonicOrbitAddress
    (H : ClassificationInput (M:=M) (S:=S)) (g : SpaceModel→SpaceModel)
    (q₀ : OrbitSpace H.flow H.outside) (y : SpaceModel) : OrbitSpace H.flow H.outside := by
  classical
  exact if h : H.R<‖g y‖ then H.actualTailQuotient ⟨g y,h⟩ else q₀

theorem rest_mass_actual_original_harmonic_B_has_smooth_cofinal_chart
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ)
    (D : RestActualOriginalPhysicalEndReceipt H τ) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ∃ R≥D.productRadius,∃ e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,
      e.target={y|R<‖y‖} ∧ ContMDiffOn CutModel CutModel ∞ e e.source ∧
      ContMDiffOn CutModel CutModel ∞ e.symm e.target ∧
      ∀ y∈e.target,(D.product (0,e.symm y)).val=
        restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
  let Q := OrbitSpace H.flow H.outside
  obtain ⟨raw,rawE⟩ := H.actualOpenTailTube_product
  let s : Q→H.actualOutsideOpen := fun q=>D.product (0,q)
  have sC : ContMDiff CutModel STModel ∞ s :=
    D.productSmooth.comp (contMDiff_const.prodMk contMDiff_id)
  have proj (q : Q) : H.actualOrbitProjection (s q)=q := D.orbit 0 q
  let J := normOriginalRestActualFourFrame D.a D.a0 D.m
  let G := restMassActualHarmonicSpatialForwardFromRaw D.m D.u
  let g := restMassActualRawSpatialInverseFromHarmonic D.a D.a0 D.m D.A.inverseChart τ
  obtain ⟨LG,RG⟩ :=
    rest_mass_actual_original_and_harmonic_spatial_maps_both_exact D.a D.a0 D.m D.u D.A.inverseChart D.left D.right τ
  have GC : Continuous G := by
    let N := normOriginalRestSpatialFrame D.m
    have nC : Continuous (normOriginalRestHarmonicSpatialDisplacement D.u) := by
      unfold normOriginalRestHarmonicSpatialDisplacement
      exact continuous_finsetSum _ (fun i _=>(D.uC i.succ).continuous.smul continuous_const)
    exact N.continuous.add (nC.comp N.continuous)
  obtain ⟨RF,_,floor⟩ := H.tailSpatial_floor
  let floorR := max (max RF H.R) (‖(normOriginalRestSpatialFrame D.m).symm.toContinuousLinearMap‖*D.preRadius)
  obtain ⟨L,cof⟩ := rest_mass_actual_same_harmonic_inverse_raw_label_cofinal
    D.a D.a0 D.m D.u (fun i=>(D.uC i).continuous) D.A D.right floorR τ
  let R := max (max D.productRadius D.cutRadius) L
  let U : Set SpaceModel := {y|R<‖y‖}
  let O : Set Q := H.actualTailQuotient '' {k : H.FarLabel|floorR<‖k.val‖ ∧ R<‖G k.val‖}
  let Z := restMassActualRawNativeTailRead H raw ∘ s
  let ξ := G ∘ normOriginalRestDensitySpatialCL ∘ Z
  have Rmax (y : SpaceModel) (hy : y∈U) : max D.productRadius D.cutRadius<‖y‖ :=
    (le_max_left _ _).trans_lt hy
  have far (y : SpaceModel) (hy : y∈U) : floorR<‖g y‖ := by
    change floorR<‖restMassActualRawSpatialInverseFromHarmonic D.a D.a0 D.m D.A.inverseChart τ y‖
    rw [rest_mass_actual_same_spatial_inverse_reads_original_label]
    exact cof y ((le_max_right _ _).trans_lt hy)
  have dom (y : SpaceModel) (hy : y∈U) : restTimeWrittenSlice τ y∈D.V :=
    D.cutDomain y ((le_max_right _ _).trans_lt (Rmax y hy))
  have gS := rest_mass_actual_same_spatial_inverse_smooth_on_cofinal_written_end D.a D.a0 D.m τ R D.A dom
  have Uo : IsOpen U := isOpen_lt continuous_const continuous_norm
  have Oo : IsOpen O := H.actualTailQuotient_openEmbedding.isOpenMap _
    ((isOpen_lt continuous_const (continuous_subtype_val : Continuous (fun k : H.FarLabel=>k.val)).norm).inter
      (isOpen_lt continuous_const ((GC.comp continuous_subtype_val).norm)))
  obtain ⟨w,hw⟩ := (actualFarSpatialTail_pathConnected H.R
    (H.selectedEnd.R₀_pos.trans H.beyond_original_radius).le).nonempty
  let q₀ : Q := H.actualTailQuotient ⟨w,hw⟩
  let η : SpaceModel→Q := restMassActualHarmonicOrbitAddress H g q₀
  have ηread (y : SpaceModel) (hy : y∈U) :
      η y=H.actualTailQuotient ⟨g y,((le_max_right RF H.R).trans (le_max_left _ _)).trans_lt (far y hy)⟩ :=
    dite_eq_left _
  have Eo : O={q|s q∈H.actualOpenTailTube ∧
      floorR<‖normOriginalRestDensitySpatialCL (Z q)‖ ∧ R<‖ξ q‖} :=
    rest_mass_actual_original_orbit_subset_is_exact_section_radius H raw rawE s proj
      (fun u=>floorR<‖u‖ ∧ R<‖G u‖)
  have GY (y : SpaceModel) (hy : y∈U) : R<‖G (g y)‖ := by
    have E : G (g y)=y := RG y
    rw [E]
    exact hy
  have ξη (y : SpaceModel) (hy : y∈U) : ξ (η y)=y := by
    rw [ηread y hy]
    let k : H.FarLabel := ⟨g y,((le_max_right RF H.R).trans (le_max_left _ _)).trans_lt (far y hy)⟩
    have O' : H.actualTailQuotient k∈O := ⟨k,⟨far y hy,GY y hy⟩,rfl⟩
    have Q' : s (H.actualTailQuotient k)∈H.actualOpenTailTube := (Eo ▸ O').1
    have e' := (rest_mass_actual_raw_tail_reader_inverts_actual_stationary_flow H raw rawE _ Q').2.2
    have lab : (raw.symm ⟨s (H.actualTailQuotient k),Q'⟩).2=k :=
      H.actualTailQuotient_openEmbedding.injective (e'.symm.trans (proj _))
    change G (normOriginalRestDensitySpatialCL (restMassActualRawNativeTailRead H raw _))=y
    rw [rest_mass_actual_raw_orbit_radius_reads_original_label H raw _ Q',lab]
    exact RG y
  have mξ : MapsTo ξ O U := fun q hq=>(Eo ▸ hq).2.2
  have mη : MapsTo η U O := by
    intro y hy
    let k : H.FarLabel := ⟨g y,((le_max_right RF H.R).trans (le_max_left _ _)).trans_lt (far y hy)⟩
    have E : η y=H.actualTailQuotient k := ηread y hy
    rw [E]
    exact ⟨k,⟨far y hy,GY y hy⟩,rfl⟩
  have ηξ (q : Q) (hq : q∈O) : η (ξ q)=q := by
    have Q' := (Eo ▸ hq).1
    let k := (raw.symm ⟨s q,Q'⟩).2
    have label : normOriginalRestDensitySpatialCL (Z q)=k.val :=
      rest_mass_actual_raw_orbit_radius_reads_original_label H raw _ Q'
    have Pr : H.actualTailQuotient k=q :=
      (rest_mass_actual_raw_tail_reader_inverts_actual_stationary_flow H raw rawE _ Q').2.2.symm.trans (proj q)
    have W : ξ q=G k.val := congrArg G label
    rw [ηread _ (mξ hq)]
    have E : g (ξ q)=k.val := by rw [W];exact LG k.val
    exact (congrArg H.actualTailQuotient (Subtype.ext E)).trans Pr
  have ξC : ContMDiffOn CutModel CutModel ∞ ξ O := by
    intro q hq
    obtain ⟨qp,qf,_⟩ := Eo ▸ hq
    have hp : H.TailFloor (normOriginalTailFrame.symm (Z q)).2 := by
      rw [norm_original_tail_frame_symm_space_reads_native_projection]
      exact floor _ (((le_max_left RF H.R).trans (le_max_left _ _)).trans_lt qf)
    have Zc := rest_mass_actual_raw_tail_read_smooth_on_true_section H raw rawE s q qp hp sC.contMDiffAt
    have Jc : ContMDiffAt 𝓘(ℝ,SpaceTimeModel) 𝓘(ℝ,SpaceTimeModel) ∞ J (Z q) :=
      J.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt
    have d : J (Z q)∈normActualRestPhysicalFarCoordinates D.preRadius :=
      rest_mass_actual_original_raw_far_is_same_preharmonic_far D.a D.a0 D.m D.preRadius _
        ((le_max_right _ _).trans_lt qf)
    have Ac : ContMDiffAt 𝓘(ℝ,SpaceTimeModel) 𝓘(ℝ,SpaceTimeModel) ∞ D.A.coordinates (J (Z q)) :=
      ((D.A.coordinatesSmooth _ d).contDiffAt (D.P.isOpen.mem_nhds d)).contMDiffAt
    have E : ξ=normOriginalRestDensitySpatialCL ∘ D.A.coordinates ∘ J ∘ Z := by
      funext z
      rw [D.coords]
      exact (rest_mass_actual_true_harmonic_forward_spatial_from_raw D.a D.a0 D.m D.u (Z z)).symm
    rw [E]
    exact (normOriginalRestDensitySpatialCL.contDiff.contMDiff.contMDiffAt.comp q
      (Ac.comp q (Jc.comp q Zc))).contMDiffWithinAt
  have ηC : ContMDiffOn CutModel CutModel ∞ η U := by
    intro y hy
    have near : H.R<‖g y‖ := ((le_max_right RF H.R).trans (le_max_left _ _)).trans_lt (far y hy)
    let k : H.FarLabel := ⟨g y,near⟩
    let u := (H.actualTailCut k).val
    have readU : u.val=H.selectedEnd.ι (g y) := H.actualTailCut_val k
    obtain ⟨π,hπ,πC,_⟩ := H.actualAmbientOrbitRead_kernel u
    let I := H.selectedEnd.ι
    have GC' := ((gS y hy).contDiffAt (Uo.mem_nhds hy)).contMDiffAt
    have base : H.selectedEnd.R₀<‖g y‖ := H.beyond_original_radius.trans near
    have ic : ContMDiffAt CutModel STModel ∞ I (g y) :=
      H.selectedEnd.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds base)
    have pc : ContMDiffAt STModel CutModel ∞ π (I (g y)) := by
      change ContMDiffAt STModel CutModel ∞ π (H.selectedEnd.ι (g y))
      rw [←readU]
      exact πC
    have C := pc.comp y (ic.comp y GC')
    have L : η=ᶠ[𝓝 y](π ∘ I ∘ g) := by
      filter_upwards [Uo.eventually_mem hy] with z hz
      rw [ηread z hz]
      let k' : H.FarLabel := ⟨g z,((le_max_right RF H.R).trans (le_max_left _ _)).trans_lt (far z hz)⟩
      change H.actualOrbitProjection (H.actualTailCut k').val=π (H.selectedEnd.ι (g z))
      rw [←hπ (H.actualTailCut k').val,H.actualTailCut_val]
    exact (C.congr_of_eventuallyEq L).contMDiffWithinAt
  let e : OpenPartialHomeomorph Q SpaceModel := {
    toFun := ξ
    invFun := η
    source := O
    target := U
    map_source' := mξ
    map_target' := mη
    left_inv' := ηξ
    right_inv' := ξη
    open_source := Oo
    open_target := Uo
    continuousOn_toFun := ξC.continuousOn
    continuousOn_invFun := ηC.continuousOn }
  refine ⟨R,((le_max_left _ _).trans (le_max_left _ _)),e,rfl,ξC,ηC,?_⟩
  intro y hy
  change (D.product (0,η y)).val=_
  rw [ηread y hy]
  exact (D.simultaneousCut y ((le_max_left _ _).trans_lt (Rmax _ hy))).2.2.2 _
    (rest_mass_actual_same_spatial_inverse_reads_original_label _ _ _ _ _ _)

#print axioms rest_mass_actual_original_harmonic_B_has_smooth_cofinal_chart
end
end EMClassification.Tod3.RestHarmonic
