import TOD2_C30R_ACTUAL_THE_HODGE_POSITIVE_ORBIT_ATLAS_USES_THE_SAME_MARKED_ADM_FINITE_FIBER_SEED_WITH_ITS_REAL_PHYSICAL_SECTION_GRAM_AND_AT_MOST_ONE_TRUE_SPATIAL_REFLECTION_M152

/-! The normalized log-polar phase may be written in the old harmonic
Cartesian chart or in its actual Hodge reflection. This result keeps
the full marked annulus and reads both ray directions in that same
end. No new outer radius, sphere coordinate or spacetime orientation
is chosen, including when both descriptions have the identical lower cut. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Tod4 Recovery SpinEnd
noncomputable section
set_option autoImplicit false

variable {Q : Type*} [TopologicalSpace Q]

theorem the_whole_matched_harmonic_outer_clock_is_the_exact_cartesian_radius_in_both_actual_gauss_hands_including_the_same_cut
    (k a : OpenPartialHomeomorph Q SpaceModel)
    (e : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (R b : ℝ) (Rb : R≤b) (kt : k.target={y : SpaceModel|R<‖y‖})
    (es : e.source={q : Q|q∈k.source ∧ b<‖k q‖})
    (rad : ∀q∈e.source,(e q).1=Real.log ‖k q‖)
    (same : a=k ∨ a=knActualReflectedPhysicalOrbitChart k) :
    a.source=k.source ∧ a.target={y : SpaceModel|R<‖y‖} ∧
      (∀q,‖a q‖=‖k q‖) ∧ e.source⊆a.source ∧
      (∀q∈e.source,(e q).1=Real.log ‖a q‖) ∧
      ∀y : SpaceModel,b<‖y‖→y∈a.target ∧ a.symm y∈e.source ∧ (e (a.symm y)).1=Real.log ‖y‖ := by
  have rows : ∃ L : SpaceModel ≃ₗᵢ[ℝ] SpaceModel,
      a.source=k.source ∧ (∀q,a q=L (k q)) ∧ (∀ y,a.symm y=k.symm (L.symm y)) ∧
      (∀y,y∈a.target↔L.symm y∈k.target) := by
    rcases same with h|h
    · subst a
      exact ⟨LinearIsometryEquiv.refl ℝ SpaceModel,rfl,fun _=>rfl,fun _=>rfl,fun _=>Iff.rfl⟩
    · rw [h]
      let L := knActualSpatialDomainHodgeSignIsometry
      refine ⟨L,?_,fun _=>rfl,fun _=>rfl,?_⟩
      · ext q
        change (q∈k.source ∧ k q∈(univ : Set SpaceModel)) ↔ q∈k.source
        simp
      · intro y
        change (y∈(univ : Set SpaceModel) ∧ L.symm y∈k.target) ↔ L.symm y∈k.target
        simp
  obtain ⟨L,hs,hf,hi,ht⟩ := rows
  have ht' : a.target={y : SpaceModel|R<‖y‖} := by
    ext y
    rw [ht y,kt]
    change R<‖L.symm y‖ ↔ R<‖y‖
    rw [L.symm.norm_map]
  have hn (q : Q) : ‖a q‖=‖k q‖ := by rw [hf,L.norm_map]
  have es' : e.source⊆a.source := by
    rw [es,hs]
    exact fun _ h=>h.1
  have depth (q : Q) (hq : q∈e.source) : (e q).1=Real.log ‖a q‖ := by
    rw [hn]
    exact rad q hq
  refine ⟨hs,ht',hn,es',depth,?_⟩
  intro y hy
  have hya : y∈a.target := ht'.symm ▸ (Rb.trans_lt hy)
  have hx : a.symm y∈e.source := by
    rw [es]
    change a.symm y∈k.source ∧ b<‖k (a.symm y)‖
    refine ⟨hs ▸ a.map_target hya,?_⟩
    rw [←hn (a.symm y),a.right_inv hya]
    exact hy
  refine ⟨hya,hx,?_⟩
  rw [depth _ hx,a.right_inv hya]

#print axioms the_whole_matched_harmonic_outer_clock_is_the_exact_cartesian_radius_in_both_actual_gauss_hands_including_the_same_cut
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
