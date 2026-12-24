import TOD6_ACTUAL_STATIONARY_EXP
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open ClassificationInput
attribute [local instance] actualPathCoverTopology

structure ClassificationInput.OriginalAffineCenteredNativePatch (H:ClassificationInput (M:=M) (S:=S)) (z:M×SpaceTimeModel) where
  lo:ℝ
  hi:ℝ
  zero:0∈Ioo lo hi
  path:ℝ→M×SpaceTimeModel
  start:path 0=z
  geo:∀t∈Ioo lo hi,H.GeoAt path t

def ClassificationInput.originalCenteredAffineDomain (H:ClassificationInput (M:=M) (S:=S)) (z:M×SpaceTimeModel):Set ℝ:=
  {t | ∃P:H.OriginalAffineCenteredNativePatch z,t∈Ioo P.lo P.hi}

theorem ClassificationInput.two_true_affine_geodesic_patches_from_one_original_phase_agree_on_the_full_intersection_of_their_signed_intervals
    {H:ClassificationInput (M:=M) (S:=S)} {z:M×SpaceTimeModel} (P Q:H.OriginalAffineCenteredNativePatch z)
    (t:ℝ)(ht:t∈Ioo P.lo P.hi)(hs:t∈Ioo Q.lo Q.hi):P.path t=Q.path t:=by
  have e:P.path 0=Q.path 0:=P.start.trans Q.start.symm
  by_cases h:t≤0
  · have pg:∀s∈Icc t 0,H.GeoAt P.path s:=fun _ hs'=>P.geo _ ⟨ht.1.trans_le hs'.1,hs'.2.trans_lt P.zero.2⟩
    have qg:∀s∈Icc t 0,H.GeoAt Q.path s:=fun _ hs'=>Q.geo _ ⟨hs.1.trans_le hs'.1,hs'.2.trans_lt Q.zero.2⟩
    exact ClassificationInput.geo_unique pg qg (right_mem_Icc.mpr h) e (left_mem_Icc.mpr h)
  · have h0:0≤t:=le_of_not_ge h
    have pg:∀s∈Icc 0 t,H.GeoAt P.path s:=fun _ hs'=>P.geo _ ⟨P.zero.1.trans_le hs'.1,hs'.2.trans_lt ht.2⟩
    have qg:∀s∈Icc 0 t,H.GeoAt Q.path s:=fun _ hs'=>Q.geo _ ⟨Q.zero.1.trans_le hs'.1,hs'.2.trans_lt hs.2⟩
    exact ClassificationInput.geo_unique pg qg (left_mem_Icc.mpr h0) e (right_mem_Icc.mpr h0)

noncomputable def ClassificationInput.originalCenteredAffinePhase (H:ClassificationInput (M:=M) (S:=S)) (z:M×SpaceTimeModel) (r:ℝ):M×SpaceTimeModel:=by
  classical
  exact if h:r∈H.originalCenteredAffineDomain z then (Classical.choose h).path r else z

theorem ClassificationInput.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity
    (H:ClassificationInput (M:=M) (S:=S)) (z:M×SpaceTimeModel):
    let I:=H.originalCenteredAffineDomain z
    let R:=H.originalCenteredAffinePhase z
    IsOpen I ∧ (∀r∈I,∀s∈I,Icc r s⊆I) ∧ R 0=z ∧
      (∀P:H.OriginalAffineCenteredNativePatch z,EqOn R P.path (Ioo P.lo P.hi)) ∧
      ∀r∈I,H.GeoAt R r:=by
  intro I R
  classical
  have agree(P:H.OriginalAffineCenteredNativePatch z)(r:ℝ)(hp:r∈Ioo P.lo P.hi):R r=P.path r:=by
    have hr:r∈I:=⟨P,hp⟩
    change H.originalCenteredAffinePhase z r=P.path r
    unfold originalCenteredAffinePhase
    rw [dite_eq_left hr]
    exact two_true_affine_geodesic_patches_from_one_original_phase_agree_on_the_full_intersection_of_their_signed_intervals _ P r (Classical.choose_spec hr) hp
  have op:IsOpen I:=isOpen_iff_mem_nhds.mpr (by
    rintro r ⟨P,hr⟩
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) (fun u hu=>⟨P,hu⟩))
  refine ⟨op,?_,?_,fun P r hr=>agree P r hr,?_⟩
  · rintro r ⟨P,hr⟩ s ⟨Q,hs⟩ u hu
    by_cases h:u≤0
    · exact ⟨P,hr.1.trans_le hu.1,h.trans_lt P.zero.2⟩
    · exact ⟨Q,Q.zero.1.trans_le (le_of_not_ge h),hu.2.trans_lt hs.2⟩
  · by_cases h:(0:ℝ)∈I
    · obtain ⟨P,hp⟩:=h
      exact (agree P _ hp).trans P.start
    · exact dite_eq_right h
  · rintro r ⟨P,hr⟩
    exact (P.geo r hr).congr ((show ∀ᶠ s:ℝ in 𝓝 r,s∈Ioo P.lo P.hi from isOpen_Ioo.mem_nhds hr).mono (agree P))
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity
