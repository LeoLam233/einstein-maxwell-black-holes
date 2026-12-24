import integration_tod3.RestActualOriginalHarmonicBChart

/-! Closed physical cofinal sets in the new harmonic chart, needed for
the native Stokes argument. Closure is proved on the same orbit space
from closed actual old tails and the same harmonic forward/inverse. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_harmonic_orbit_closed_radii_from_same_original_tail
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (R₀ : ℝ) (R0 : D.productRadius≤R₀)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (eT : e.target={y|R₀<‖y‖})
    (read : ∀ y∈e.target,(D.product (0,e.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) :
    ∃ R≥R₀,∀ r>R,IsClosed {q : OrbitSpace H.flow H.outside | q∈e.source ∧ r≤‖e q‖} := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  let Y := OrbitSpace H.flow H.outside
  let s : Y→H.actualOutsideOpen := fun q=>D.product (0,q)
  have sC : ContMDiff CutModel STModel ∞ s := D.productSmooth.comp (contMDiff_const.prodMk contMDiff_id)
  have orbit (q : Y) : H.actualOrbitProjection (s q)=q := D.orbit 0 q
  obtain ⟨T,_,C⟩ := rest_mass_actual_original_closed_tails_in_same_orbit H
  obtain ⟨J,_,Floor⟩ := H.tailSpatial_floor
  obtain ⟨raw,rawE⟩ := H.actualOpenTailTube_product
  let P := max T (J+1)
  let K : Set Y := H.actualTailQuotient '' {u : H.FarLabel|P≤‖u.val‖}
  let z := restMassActualRawNativeTailRead H raw ∘ s
  let x := normOriginalRestDensitySpatialCL ∘ z
  let G := restMassActualHarmonicSpatialForwardFromRaw D.m D.u
  let g := restMassActualRawSpatialInverseFromHarmonic D.a D.a0 D.m D.A.inverseChart τ
  obtain ⟨gG,Gg⟩ := rest_mass_actual_original_and_harmonic_spatial_maps_both_exact
    D.a D.a0 D.m D.u D.A.inverseChart D.left D.right τ
  have GC : Continuous G := by
    let N := normOriginalRestSpatialFrame D.m
    have d : Continuous (normOriginalRestHarmonicSpatialDisplacement D.u) := by
      unfold normOriginalRestHarmonicSpatialDisplacement
      exact continuous_finsetSum _ (fun i _=>(D.uC i.succ).continuous.smul continuous_const)
    exact N.continuous.add (d.comp N.continuous)
  have E : K={q|s q∈H.actualOpenTailTube ∧ P≤‖x q‖} :=
    rest_mass_actual_original_orbit_subset_is_exact_section_radius H raw rawE s orbit (fun v=>P≤‖v‖)
  have Kclosed : IsClosed K := C P (le_max_left _ _)
  have normC : ContinuousOn (fun q=>‖G (x q)‖) K := by
    intro q hq
    obtain ⟨tube,L⟩ := E ▸ hq
    have hf : H.TailFloor (normOriginalTailFrame.symm (z q)).2 := by
      rw [norm_original_tail_frame_symm_space_reads_native_projection]
      exact Floor _ ((lt_add_one J).trans_le ((le_max_right _ _).trans L))
    have hZ := rest_mass_actual_raw_tail_read_smooth_on_true_section H raw rawE s q tube hf sC.contMDiffAt
    have hX : ContinuousAt x q := normOriginalRestDensitySpatialCL.continuous.continuousAt.comp hZ.continuousAt
    exact (GC.norm.continuousAt.comp hX).continuousWithinAt
  obtain ⟨L,Lc⟩ := rest_mass_actual_same_harmonic_inverse_raw_label_cofinal D.a D.a0 D.m D.u
    (fun i=>(D.uC i).continuous) D.A D.right P τ
  let R := max R₀ L
  have LR : L≤R := le_max_right _ _
  have R1 : R₀≤R := le_max_left _ _
  refine ⟨R,R1,?_⟩
  intro r hr
  have actual_inverse (y : SpaceModel) (hy : y∈e.target) :
      ∃ k : H.FarLabel,k.val=g y ∧ H.actualTailQuotient k=e.symm y := by
    have yR : R₀<‖y‖ := by
      change y∈{x : SpaceModel|R₀<‖x‖}
      rwa [←eT]
    have A := D.simultaneousCut y (R0.trans_lt yR)
    let b := (normOriginalTailFrame.symm ((normOriginalRestActualFourFrame D.a D.a0 D.m).symm
      (D.A.inverseChart (restTimeWrittenSlice τ y)))).2
    let k : H.FarLabel := ⟨b,A.2.1⟩
    have Kread := A.2.2.2 k rfl
    have Ke : (D.product (0,H.actualTailQuotient k)).val=(D.product (0,e.symm y)).val :=
      Kread.trans (read y hy).symm
    exact ⟨k,(rest_mass_actual_same_spatial_inverse_reads_original_label _ _ _ _ _ _).symm,
      congrArg Prod.snd (D.product.injective (Subtype.ext Ke))⟩
  let W : Set K := (fun q : K=>‖G (x q.val)‖) ⁻¹' Ici r
  have cw : IsClosed W := isClosed_Ici.preimage (continuousOn_iff_continuous_domRestrict.mp normC)
  have SI : IsClosed ((Subtype.val : K→Y) '' W) :=
    Kclosed.isClosedEmbedding_subtypeVal.isClosedMap _ cw
  have Z (k : H.FarLabel) (q : Y) (hq : H.actualTailQuotient k=q) : x q=k.val := by
    have M : q∈H.actualTailQuotient '' {u : H.FarLabel|u.val=k.val} := ⟨k,rfl,hq⟩
    exact ((rest_mass_actual_original_orbit_subset_is_exact_section_radius H raw rawE s orbit
      (fun w=>w=k.val)) ▸ M).2
  have eq : ((Subtype.val : K→Y) '' W)={q : Y|q∈e.source ∧ r≤‖e q‖} := by
    ext q
    constructor
    · rintro ⟨q',hq',rfl⟩
      let y := G (x q'.val)
      have ry : r≤‖y‖ := hq'
      have yt : y∈e.target := eT.symm ▸ ((R1.trans_lt hr).trans_le ry)
      obtain ⟨k,kv,hk⟩ := actual_inverse y yt
      obtain ⟨j,_,jQ⟩ := q'.property
      have Ek : k.val=j.val := kv.trans ((gG (x q'.val)).trans (Z j q'.val jQ))
      have qc : e.symm y=q'.val := hk.symm.trans ((congrArg H.actualTailQuotient (Subtype.ext Ek)).trans jQ)
      have eQ : q'.val∈e.source := qc ▸ e.map_target yt
      refine ⟨eQ,?_⟩
      rw [←qc,e.right_inv yt]
      exact ry
    · rintro ⟨hq,rq⟩
      let y := e q
      have yt : y∈e.target := e.map_source hq
      obtain ⟨k,kv,hk⟩ := actual_inverse y yt
      have kq : H.actualTailQuotient k=q := hk.trans (e.left_inv hq)
      have far : P<‖g y‖ := by
        have E : g y=(normOriginalTailFrame.symm ((normOriginalRestActualFourFrame D.a D.a0 D.m).symm
          (D.A.inverseChart (restTimeWrittenSlice τ y)))).2 :=
          rest_mass_actual_same_spatial_inverse_reads_original_label _ _ _ _ _ _
        rw [E]
        exact Lc y ((LR.trans_lt hr).trans_le rq)
      have kK : q∈K := ⟨k,by change P≤‖k.val‖; rw [kv]; exact far.le,kq⟩
      refine ⟨⟨q,kK⟩,?_,rfl⟩
      change r≤‖G (x q)‖
      have eg : G (g y)=y := Gg y
      rw [Z k q kq,kv,eg]
      exact rq
  rwa [←eq]

#print axioms rest_mass_actual_harmonic_orbit_closed_radii_from_same_original_tail
end
end EMClassification.Tod3.RestHarmonic
