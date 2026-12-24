import integration_tod3.RestActualOriginalPhysicalOrbitCutoff
import integration_tod3.RestActualOriginalSectionHarmonicClock
import integration_tod3.RestActualOriginalDOCSectionRebase

/-! Rebase the original stationary DOC product to the actual fixed
harmonic time on the same physical outer end. The change is one
globally smooth time shear, and is exactly identity before the
cutoff, with no global one-chart assumption. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4
open scoped Topology ContDiff Manifold NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_original_DOC_product_produces_fixed_same_harmonic_cut
    (H : ClassificationInput (M:=M) (S:=S))
    (a : ℝ) (a0 : 0<a) (v : SpaceModel) (u : Ix4→SpaceModel→ℝ)
    (R τ : ℝ) {V : Set SpaceTimeModel}
    {P : RestActualOriginalStationaryFields (normActualRestPhysicalFarCoordinates R)}
    (A : RestActualSolvedHarmonicShear P V)
    (coords : A.coordinates=normActualRestWholeHarmonicCoordinates u)
    (inv : ∀ z,A.inverseChart (normActualRestWholeHarmonicCoordinates u z)=z) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ∃ R' : ℝ,H.R<R' ∧
    ∃ b : (ℝ × OrbitSpace H.flow H.outside) ≃ H.actualOutsideOpen,
      ContMDiff (RModel.prod CutModel) STModel ∞ b ∧
      ContMDiff STModel (RModel.prod CutModel) ∞ b.symm ∧
      (∀ t q,H.actualOrbitProjection (b (t,q))=q) ∧
      (∀ t q,(b (t,q)).val=H.flow.eval t (b (0,q)).val) ∧
      ∀ k : H.FarLabel,R'≤‖k.val‖→
        (b (0,H.actualTailQuotient k)).val=
          restMassActualOriginalHarmonicTailPoint H a a0 v A.inverseChart
            (restTimeWrittenSlice τ (normOriginalRestDensitySpatialCL (normActualRestWholeHarmonicCoordinates u
              (normOriginalRestActualFourFrame a a0 v (normOriginalTailFrame (0,k.val)))))) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  let Q := OrbitSpace H.flow H.outside
  obtain ⟨_,_,E,Ec,Ei,Co,fl⟩ := H.actualSmoothAffineProduct
  let s : Q→H.actualOutsideOpen := fun q=>E.symm (0,q)
  have sC : ContMDiff CutModel STModel ∞ s :=
    Ei.comp (contMDiff_const.prodMk contMDiff_id)
  have proj (q : Q) : H.actualOrbitProjection (s q)=q := by
    have h := congrArg Prod.snd (Co (s q))
    change (E (E.symm (0,q))).2=H.actualOrbitProjection (s q) at h
    rw [E.apply_symm_apply] at h
    exact h.symm
  obtain ⟨e,eRead⟩ := H.actualOpenTailTube_product
  obtain ⟨RF,_,floor⟩ := H.tailSpatial_floor
  let F := max RF (‖(normOriginalRestSpatialFrame v).symm.toContinuousLinearMap‖*R)
  have floor' (x : SpaceModel) (hx : F<‖x‖) : H.TailFloor x := floor _ ((le_max_left _ _).trans_lt hx)
  obtain ⟨R₁,R₁F,ex⟩ := rest_mass_actual_same_original_end_produces_orbit_cutoff H e eRead s proj F floor' sC
  let R' := R₁+1
  have R'₁ : R₁<R' := lt_add_one _
  let O := H.actualTailQuotient '' {u : H.FarLabel|R₁<‖u.val‖}
  let Tail := H.actualTailQuotient '' {u : H.FarLabel|R'≤‖u.val‖}
  obtain ⟨χ,Oopen,sub,χC,off,one,close⟩ := ex R' R'₁
  let Z : Q→SpaceTimeModel := restMassActualRawNativeTailRead H e ∘ s
  let L := normOriginalRestActualFourFrame a a0 v
  let W := normActualRestWholeHarmonicCoordinates u ∘ L
  let clock : Q→ℝ := fun q=>a⁻¹*(τ-(A.coordinates (L (Z q))) 0)
  have clockC : ContMDiffOn CutModel RModel ∞ clock O := by
    intro q hq
    obtain ⟨qp,hFq⟩ := close q hq
    have Fq : F<‖normOriginalRestDensitySpatialCL (Z q)‖ :=
      ((le_max_right H.R F).trans_lt R₁F).trans hFq
    have hf : H.TailFloor (normOriginalTailFrame.symm (Z q)).2 := by
      rw [norm_original_tail_frame_symm_space_reads_native_projection]
      exact floor' _ Fq
    have farQ : ‖(normOriginalRestSpatialFrame v).symm.toContinuousLinearMap‖*R<
        ‖normOriginalRestDensitySpatialCL (Z q)‖ := (le_max_right _ _).trans_lt Fq
    exact (rest_mass_actual_original_section_harmonic_clock_cinfty H e eRead s a a0 v R τ A
      q qp hf farQ sC.contMDiffAt).contMDiffWithinAt
  let α := fun q=>χ q*clock q
  have αC : ContMDiff CutModel RModel ∞ α :=
    rest_mass_actual_compose_end_clock_by_true_cutoff O Oopen χ clock χC clockC off
  let sh := restMassActualStationarySectionShear α
  have shC : ContMDiff (RModel.prod CutModel) (RModel.prod CutModel) ∞ sh :=
    (contMDiff_fst.add (αC.comp contMDiff_snd)).prodMk contMDiff_snd
  have shiC : ContMDiff (RModel.prod CutModel) (RModel.prod CutModel) ∞ sh.symm :=
    (contMDiff_fst.sub (αC.comp contMDiff_snd)).prodMk contMDiff_snd
  let b := sh.trans E.symm
  have bproj : ∀ t q,H.actualOrbitProjection (b (t,q))=q := by
    intro t q
    have h := congrArg Prod.snd (Co (b (t,q)))
    change (E (E.symm (t+α q,q))).2=H.actualOrbitProjection (b (t,q)) at h
    rw [E.apply_symm_apply] at h
    exact h.symm
  have bflow : ∀ t q,(b (t,q)).val=H.flow.eval t (b (0,q)).val := by
    intro t q
    change (E.symm (t+α q,q)).val=H.flow.eval t (E.symm (0+α q,q)).val
    rw [zero_add,fl (t+α q) q,fl (α q) q,H.flow.add]
  refine ⟨R',((le_max_left H.R F).trans_lt R₁F).trans R'₁,
    b,Ei.comp shC,shiC.comp Ec,bproj,bflow,?_⟩
  intro k hk
  let q := H.actualTailQuotient k
  have qt : q∈Tail := ⟨k,hk,rfl⟩
  have qo := sub qt
  have qp := (close q qo).1
  have zData := rest_mass_actual_raw_tail_reader_inverts_actual_stationary_flow H e eRead (s q) qp
  have Klab : (e.symm ⟨s q,qp⟩).2=k :=
    H.actualTailQuotient_openEmbedding.injective (zData.2.2.symm.trans (proj q))
  have rawZ : normOriginalRestDensitySpatialCL (Z q)=k.val := by
    change normOriginalRestDensitySpatialCL (restMassActualRawNativeTailRead H e (s q))=k.val
    rw [rest_mass_actual_raw_orbit_radius_reads_original_label H e (s q) qp,Klab]
  have spatial : normOriginalRestDensitySpatialCL (W (Z q))=
      normOriginalRestDensitySpatialCL (W (normOriginalTailFrame (0,k.val))) := by
    change normOriginalRestDensitySpatialCL (normActualRestWholeHarmonicCoordinates u (L (Z q)))=
      normOriginalRestDensitySpatialCL (normActualRestWholeHarmonicCoordinates u (L (normOriginalTailFrame (0,k.val))))
    rw [norm_actual_rest_whole_harmonic_same_spatial_shear,norm_actual_rest_whole_harmonic_same_spatial_shear,
      rest_mass_actual_forward_rest_frame_same_spatial_projection,rest_mass_actual_forward_rest_frame_same_spatial_projection,
      rawZ,←norm_original_tail_frame_symm_space_reads_native_projection,normOriginalTailFrame.symm_apply_apply]
  have αeq : α q=a⁻¹*(τ-(W (Z q)) 0) := by
    change χ q*(a⁻¹*(τ-(A.coordinates (L (Z q))) 0))=_
    rw [one q qt,one_mul,coords]
    rfl
  have zPhys : H.normTailPhysicalPoint (Z q)=(s q).val := zData.1
  have reach := rest_mass_actual_flow_shift_reaches_same_fixed_harmonic_cut H a a0 v u A inv (Z q) τ
  change restMassActualOriginalHarmonicTailPoint H a a0 v A.inverseChart
    (restTimeWrittenSlice τ (normOriginalRestDensitySpatialCL (W (Z q))))=
    H.flow.eval (a⁻¹*(τ-(W (Z q)) 0)) (H.normTailPhysicalPoint (Z q)) at reach
  rw [spatial,←αeq,zPhys] at reach
  change (E.symm (0+α q,q)).val=_
  rw [zero_add,fl (α q) q]
  exact reach.symm

#print axioms rest_mass_actual_original_DOC_product_produces_fixed_same_harmonic_cut
end
end EMClassification.Tod3.RestHarmonic
