import integration_tod3.RestActualOriginalHarmonicCofinality
import integration_tod3.RestActualHarmonicClosedOrbitRadii

/-! The literal harmonic ADM chart has the same far orbit as the
original raw marking in both cofinal directions. Reverse cofinality
does not assume an inverse formula outside the actual chart. The
genuine harmonic sphere is compact, so a sufficiently far connected
raw tail misses it and lies wholly on the one observed side. Only the original stationary receipt and its own closed harmonic radii are used; the optical lapse and the chosen Gauss/Dirac branch are not part of this topological statement. -/
namespace EMClassification.Tod3.C30RSeatSpinStationaryCofinality
open Set Filter Function Metric Topology Tod4 RestHarmonic ChartCovariance StationaryRicci
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_the_same_marked_harmonic_inverse_and_the_true_raw_far_orbit_agree_cofinally_in_both_directions
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (R:ℝ)
    (rk:D.productRadius≤R) (target:k.target={y|R<‖y‖})
    (cut:∀y∈k.target,(D.product (0,k.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)):
    (∀ r,∃ b,∀ y:SpaceModel,b<‖y‖→ y∈k.target ∧
      ∃ u:H.FarLabel,r<‖u.val‖ ∧ k.symm y=H.actualTailQuotient u) ∧
    ∃ T≥R,(∀ b,T<b→IsClosed {q|q∈k.source ∧ b≤‖k q‖}) ∧
      ∀ b,T<b→∃ r>H.R,∀ u:H.FarLabel,r<‖u.val‖→
        H.actualTailQuotient u∈k.source ∧ b<‖k (H.actualTailQuotient u)‖ := by
  let X:=OrbitSpace H.flow H.outside
  have raw (r:ℝ):∃ b,∀ y:SpaceModel,b<‖y‖→y∈k.target ∧
      ∃ u:H.FarLabel,r<‖u.val‖ ∧ k.symm y=H.actualTailQuotient u := by
    obtain ⟨b,old⟩:=rest_mass_actual_same_harmonic_inverse_raw_label_cofinal
      D.a D.a0 D.m D.u (fun i=>(D.uC i).continuous) D.A D.right r τ
    refine ⟨max R b,fun y d=>?_⟩
    have yr:R<‖y‖ := (le_max_left _ _).trans_lt d
    have yk:y∈k.target := by rw [target];exact yr
    let z:= (normOriginalTailFrame.symm ((normOriginalRestActualFourFrame D.a D.a0 D.m).symm
      (D.A.inverseChart (restTimeWrittenSlice τ y)))).2
    obtain ⟨_,lower,_,label⟩:=D.simultaneousCut y (rk.trans_lt yr)
    let u:H.FarLabel:=⟨z,lower⟩
    have eq: (D.product (0,k.symm y)).val=(D.product (0,H.actualTailQuotient u)).val :=
      (cut y yk).trans (label u rfl).symm
    refine ⟨yk,u,old y ((le_max_right _ _).trans_lt d),?_⟩
    exact congrArg Prod.snd (D.product.injective (Subtype.ext eq))
  obtain ⟨T,TR,closed⟩:=rest_mass_actual_harmonic_orbit_closed_radii_from_same_original_tail H τ D R rk k target cut
  refine ⟨raw,T,TR,closed,?_⟩
  intro b bt
  have br:R<b:=TR.trans_lt bt
  let O:Set X:={q|q∈k.source ∧ b<‖k q‖}
  let F:Set X:={q|q∈k.source ∧ b≤‖k q‖}
  let Rm:=Metric.sphere (0:SpaceModel) b
  let K:=k.symm '' Rm
  have ao:IsOpen O := k.continuousOn.norm.isOpen_inter_preimage k.open_source isOpen_Ioi
  have bo:IsOpen Fᶜ := (closed b bt).isOpen_compl
  have Fo:Disjoint O Fᶜ := Set.disjoint_left.mpr (fun _ h n=>n ⟨h.1,h.2.le⟩)
  have Rt : Rm⊆k.target := by
    intro y hy
    have eq:‖y‖=b:=by simpa only [Rm,Metric.mem_sphere,dist_zero_right] using hy
    rw [target]
    change R<‖y‖
    rw [eq]
    exact br
  have Kc:IsCompact K := (isCompact_sphere (0:SpaceModel) b).image_of_continuousOn (k.symm.continuousOn.mono Rt)
  obtain ⟨r,hR,avoid⟩:=rest_mass_actual_original_orbits_escape_same_physical_compact H K Kc
  let B:Set X:=H.actualTailQuotient '' {u:H.FarLabel|r<‖u.val‖}
  have bp:0≤r := (H.selectedEnd.R₀_pos.trans H.beyond_original_radius).le.trans hR.le
  have pre : IsPreconnected B := by
    let V := {y:SpaceModel|r<‖y‖}
    let U : V → H.FarLabel := fun y=>⟨y.val,hR.trans y.property⟩
    have vp : IsPathConnected V:=actualFarSpatialTail_pathConnected r bp
    have vc : IsPreconnected V:=(IsPathConnected.isConnected vp).isPreconnected
    letI : PreconnectedSpace V:=isPreconnected_iff_preconnectedSpace.mp vc
    have lc:Continuous U:=continuous_subtype_val.subtype_mk _
    have I : IsPreconnected (range (H.actualTailQuotient ∘ U)) := by
      rw [←image_univ]
      exact isPreconnected_univ.image _ (H.actualTailQuotient_openEmbedding.continuous.comp lc).continuousOn
    have eq:range (H.actualTailQuotient ∘ U)=B:=by
      ext q
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨U y,y.property,rfl⟩
      · rintro ⟨u,hu,rfl⟩
        exact ⟨⟨u.val,hu⟩,by
          change H.actualTailQuotient (U ⟨u.val,hu⟩)=H.actualTailQuotient u
          exact congrArg H.actualTailQuotient (Subtype.ext rfl)⟩
    exact eq ▸ I
  have cover:B⊆O∪Fᶜ:=by
    rintro q ⟨u,hu,rfl⟩
    by_cases h:H.actualTailQuotient u∈F
    · have eq : b<‖k (H.actualTailQuotient u)‖ := by
        by_contra! le
        have U:k (H.actualTailQuotient u)∈Rm:=by
          simpa only [Rm,Metric.mem_sphere,dist_zero_right] using le_antisymm le h.2
        exact avoid u hu.le ⟨_,U,k.left_inv h.1⟩
      exact Or.inl ⟨h.1,eq⟩
    · exact Or.inr h
  obtain ⟨s,back⟩:=raw r
  let b₁:=max b (max s 0)
  have bp₁:0≤b₁:=(le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨y,hy⟩:=(actualFarSpatialTail_pathConnected b₁ bp₁).nonempty
  have yy:b₁<‖y‖ := hy
  have bh:b<‖y‖:=(le_max_left _ _).trans_lt yy
  obtain ⟨yt,u,hu,same⟩:=back y (((le_max_left _ _).trans (le_max_right _ _)).trans_lt yy)
  have meeting:(B∩O).Nonempty:=by
    refine ⟨k.symm y,⟨u,hu,same.symm⟩,k.map_target yt,?_⟩
    rwa [k.right_inv yt]
  have all:B⊆O:=pre.subset_left_of_subset_union ao bo Fo cover meeting
  exact ⟨r,hR,fun u hu=>all ⟨u,hu,rfl⟩⟩

#print axioms actual_the_same_marked_harmonic_inverse_and_the_true_raw_far_orbit_agree_cofinally_in_both_directions
end
end EMClassification.Tod3.C30RSeatSpinStationaryCofinality
