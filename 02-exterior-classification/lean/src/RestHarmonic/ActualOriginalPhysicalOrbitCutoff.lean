import integration_tod3.RestActualOriginalRawOrbitSection
import integration_tod3.RestActualOriginalClosedTailCutoff
import integration_tod3.RestActualMassPoleHarmonic

/-! The actual old orbit radius on a physical section. Comparisons of
this radius are exactly the original selected-end subsets, so the
closed-tail cutoff is now produced on the real orbit manifold. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_raw_orbit_radius_reads_original_label
    (H : ClassificationInput (M:=M) (S:=S)) (e : (ℝ × H.FarLabel) ≃ₜ H.actualOpenTailTube)
    (p : H.outside) (hp : p∈H.actualOpenTailTube) :
    normOriginalRestDensitySpatialCL (restMassActualRawNativeTailRead H e p)=(e.symm ⟨p,hp⟩).2.val := by
  rw [←norm_original_tail_frame_symm_space_reads_native_projection]
  unfold restMassActualRawNativeTailRead
  rw [dite_eq_left hp,normOriginalTailFrame.symm_apply_apply]

theorem rest_mass_actual_original_orbit_subset_is_exact_section_radius
    (H : ClassificationInput (M:=M) (S:=S)) (e : (ℝ × H.FarLabel) ≃ₜ H.actualOpenTailTube)
    (eRead : ∀ a,(e a).val.val=H.flow.eval a.1 (H.selectedEnd.ι a.2.val))
    (s : OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (proj : ∀ q,H.actualOrbitProjection (s q)=q) (C : SpaceModel→Prop) :
    H.actualTailQuotient '' {u : H.FarLabel|C u.val}=
      {q|s q∈H.actualOpenTailTube ∧ C (normOriginalRestDensitySpatialCL (restMassActualRawNativeTailRead H e (s q)))} := by
  ext q
  constructor
  · rintro ⟨u,hu,huQ⟩
    have sq : s q∈H.actualOpenTailTube := by
      rw [H.actualOpenTailTube_eq_preimage]
      exact ⟨u,huQ.trans (proj q).symm⟩
    have orbit := (rest_mass_actual_raw_tail_reader_inverts_actual_stationary_flow H e eRead (s q) sq).2.2
    have same : (e.symm ⟨s q,sq⟩).2=u :=
      H.actualTailQuotient_openEmbedding.injective (orbit.symm.trans ((proj q).trans huQ.symm))
    refine ⟨sq,?_⟩
    rwa [rest_mass_actual_raw_orbit_radius_reads_original_label H e (s q) sq,same]
  · rintro ⟨hq,hr⟩
    refine ⟨(e.symm ⟨s q,hq⟩).2,?_,?_⟩
    · change C (e.symm ⟨s q,hq⟩).2.val
      exact (rest_mass_actual_raw_orbit_radius_reads_original_label H e (s q) hq) ▸ hr
    · exact (rest_mass_actual_raw_tail_reader_inverts_actual_stationary_flow H e eRead (s q) hq).2.2.symm.trans (proj q)

theorem rest_mass_actual_same_original_end_produces_orbit_cutoff
    (H : ClassificationInput (M:=M) (S:=S)) (e : (ℝ × H.FarLabel) ≃ₜ H.actualOpenTailTube)
    (eRead : ∀ a,(e a).val.val=H.flow.eval a.1 (H.selectedEnd.ι a.2.val))
    (s : OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (proj : ∀ q,H.actualOrbitProjection (s q)=q) (F : ℝ)
    (Floor : ∀ x : SpaceModel,F<‖x‖→H.TailFloor x) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiff CutModel STModel ∞ s →
    ∃ R₁ : ℝ,max H.R F<R₁ ∧ ∀ R>R₁,
      let O := H.actualTailQuotient '' {u : H.FarLabel|R₁<‖u.val‖}
      let Tail := H.actualTailQuotient '' {u : H.FarLabel|R≤‖u.val‖}
      let ρ := fun q=>‖normOriginalRestDensitySpatialCL (restMassActualRawNativeTailRead H e (s q))‖
      ∃ χ : OrbitSpace H.flow H.outside→ℝ,
        IsOpen O ∧ Tail⊆O ∧ ContMDiff CutModel RModel ∞ χ ∧
        (∀ q∉O,χ=ᶠ[𝓝 q](fun _=>0)) ∧ (∀ q∈Tail,χ q=1) ∧
        (∀ q∈O,s q∈H.actualOpenTailTube ∧ R₁<ρ q) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro sC
  obtain ⟨T,_,closed⟩ := rest_mass_actual_original_closed_tails_in_same_orbit H
  let R₁ := max (max H.R F+1) T
  have R₁gt : max H.R F<R₁ := (lt_add_one _).trans_le (le_max_left _ _)
  refine ⟨R₁,R₁gt,fun R HR=>?_⟩
  let O := H.actualTailQuotient '' {u : H.FarLabel|R₁<‖u.val‖}
  let Tail := H.actualTailQuotient '' {u : H.FarLabel|R≤‖u.val‖}
  let ρ := fun q=>‖normOriginalRestDensitySpatialCL (restMassActualRawNativeTailRead H e (s q))‖
  have Eo : O={q|s q∈H.actualOpenTailTube ∧ R₁<ρ q} :=
    rest_mass_actual_original_orbit_subset_is_exact_section_radius H e eRead s proj (fun u=>R₁<‖u‖)
  have Et : Tail={q|s q∈H.actualOpenTailTube ∧ R≤ρ q} :=
    rest_mass_actual_original_orbit_subset_is_exact_section_radius H e eRead s proj (fun u=>R≤‖u‖)
  have isO : IsOpen O := H.actualTailQuotient_openEmbedding.isOpenMap _
    (isOpen_lt continuous_const (continuous_subtype_val : Continuous (fun u : H.FarLabel=>u.val)).norm)
  have ρC : ContMDiffOn CutModel RModel ∞ ρ O := by
    intro q hq
    obtain ⟨hp,far⟩ := Eo ▸ hq
    have G : F<ρ q := ((le_max_right H.R F).trans_lt R₁gt).trans far
    have hF : H.TailFloor (normOriginalTailFrame.symm (restMassActualRawNativeTailRead H e (s q))).2 := by
      rw [norm_original_tail_frame_symm_space_reads_native_projection]
      exact Floor _ G
    have sm := rest_mass_actual_raw_tail_read_smooth_on_true_section H e eRead s q hp hF sC.contMDiffAt
    have Z : ContMDiffAt CutModel CutModel ∞
        (normOriginalRestDensitySpatialCL ∘ restMassActualRawNativeTailRead H e ∘ s) q :=
      normOriginalRestDensitySpatialCL.contDiff.contMDiff.contMDiffAt.comp q sm
    have N : (normOriginalRestDensitySpatialCL ∘ restMassActualRawNativeTailRead H e ∘ s) q≠0 := by
      apply norm_pos_iff.mp
      exact (H.selectedEnd.R₀_pos.trans H.beyond_original_radius).trans
        (((le_max_left H.R F).trans_lt R₁gt).trans far)
    have NS := (contDiffAt_norm ℝ N : ContDiffAt ℝ ∞ (fun z : SpaceModel=>‖z‖) _).contMDiffAt
    exact (NS.comp q Z).contMDiffWithinAt
  have leftmid : R₁<(R₁+R)/2 := by linarith only [HR]
  have rightmid : (R₁+R)/2<R := by linarith only [HR]
  have support : IsClosed {q|q∈O ∧ ((R₁+R)/2)≤ρ q} := by
    let B := H.actualTailQuotient '' {u : H.FarLabel|((R₁+R)/2)≤‖u.val‖}
    have Eb : B={q|s q∈H.actualOpenTailTube ∧ ((R₁+R)/2)≤ρ q} :=
      rest_mass_actual_original_orbit_subset_is_exact_section_radius H e eRead s proj (fun u=>((R₁+R)/2)≤‖u‖)
    have eq : {q|q∈O ∧ ((R₁+R)/2)≤ρ q}=B := by
      rw [Eo,Eb]
      ext q
      constructor
      · exact fun h=>⟨h.1.1,h.2⟩
      · exact fun h=>⟨⟨h.1,leftmid.trans_le h.2⟩,h.2⟩
    rw [eq]
    exact closed _ ((le_max_right _ _).trans leftmid.le)
  let χ := restMassActualClosedTailCutoff O ρ ((R₁+R)/2) R
  have τ := rest_mass_actual_closed_tail_cutoff_smooth O isO ρ ρC _ _ rightmid support
  have Sub : Tail⊆O := by
    rw [Eo,Et]
    exact fun _ h=>⟨h.1,HR.trans_le h.2⟩
  refine ⟨χ,isO,Sub,τ.1,τ.2,?_ ,?_⟩
  · intro q hq
    have hT : q∈Tail := hq
    rw [Et] at hT
    have D : R≤ρ q := hT.2
    exact rest_mass_actual_closed_tail_cutoff_one_on_deeper_real_tail O ρ _ _ rightmid q (Sub hq) D
  · intro q hq
    have hq' : q∈O := hq
    rw [Eo] at hq'
    exact hq'

#print axioms rest_mass_actual_raw_orbit_radius_reads_original_label
#print axioms rest_mass_actual_original_orbit_subset_is_exact_section_radius
#print axioms rest_mass_actual_same_original_end_produces_orbit_cutoff
end
end EMClassification.Tod3.RestHarmonic
