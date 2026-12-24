import C30RTod5TheSelectedOriginalFarLabelsGiveTheirOwnOpenLogarithmicSphereAndClosedPhysicalTailsR3
import C30RSeatEndsTheGenuineUnitCountedMaterialCollarHasItsOwnCompleteLogarithmicCoordinateAndClosedDeepTruncationsOnTheOriginalOrbitSpaceR2

namespace EMClassification.Tod4
open Set Filter Function Metric Topology C30RSeatEnds
open Tod3.SpinObstruction
open scoped Topology Manifold ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

def c30rTod5ActualLogStrictDeep {Q Y : Type*} [TopologicalSpace Q] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Q (ℝ×Y)) (a : ℝ) : Set Q :=
  {q | q∈e.source ∧ a<(e q).1}

theorem c30rTod5_own_log_strict_deep_open {Q Y : Type*} [TopologicalSpace Q]
    [TopologicalSpace Y] (e : OpenPartialHomeomorph Q (ℝ×Y)) (a : ℝ) :
    IsOpen (c30rTod5ActualLogStrictDeep e a) :=
  (e.continuousOn.fst).isOpen_inter_preimage e.open_source isOpen_Ioi

/-- Keep the actual separated labels, their original physical b maps,
and the actual old AF orbit marking. Upon the true unit count, all
these products arise on the *same* quotient. Finite annuli abutting
the first open cut are taken in the physically larger old collars,
not in the just-truncated open products. Hence every later strict
cut has a closed compact complement. -/
theorem c30rTod5_original_unit_count_supplies_one_AF_and_all_original_inner_logs_with_late_compact_physical_core
    {H : ClassificationInput (M:=M) (S:=S)} (R : OriginalC30RSignedDegreeSection H)
    (onto : Surjective (fun p:R.sectionSet=>H.actualOrbitProjection p.val))
    (D : ∀ i:edgeComponents R.sectionSet,PhysicalReferenceForOneOriginalMark R i)
    (v : ∀ i,↥(Ioo (0:ℝ) (D i).a)) (usable : ∀ i,(v i).val<(D i).use)
    (K : Set (OrbitSpace H.flow H.outside)) (compact : IsCompact K)
    (unique :
      let remote := (Subtype.val : H.outside→M) ⁻¹' endTail H.selectedEnd.ι R.R
      ∀ q,q∉K→q∉H.actualOrbitProjection '' remote→
        Subsingleton ((i:edgeComponents R.sectionSet) × actualSourceBranchFibre (D i) (v i).val q)) :
    let Q := OrbitSpace H.flow H.outside
    let I := edgeComponents R.sectionSet
    ∃ (r : ℝ) (_ : R.R<r) (t : I→ℝ),
    ∃ eOuter : OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere),
    ∃ e : ∀ i : I,OpenPartialHomeomorph Q (ℝ×↥i.val),
      eOuter.source=H.actualTailQuotient '' {u:H.FarLabel | r<‖u.val‖} ∧
      eOuter.target=Ioi (Real.log r) ×ˢ (univ : Set ActualEndUnitSphere) ∧
      (∀ u:H.FarLabel,r<‖u.val‖→
        (eOuter (H.actualTailQuotient u)).1=Real.log ‖u.val‖ ∧
        (eOuter (H.actualTailQuotient u)).2.val=‖u.val‖⁻¹ • u.val) ∧
      (∀ i,t i∈Ioo (0:ℝ) (D i).a ∧
        (e i).source=(D i).b '' {z | z.1.val<t i} ∧
        (e i).target=Ioi (-Real.log (t i)) ×ˢ (univ : Set ↥i.val) ∧
        (∀ a, -Real.log (t i)<a→IsClosed {q:Q | q∈(e i).source ∧ a≤(e i q).1}) ∧
        ∀ a, -Real.log (t i)<a → ∀ y:↥i.val,∃ z : ↥(Ioo (0:ℝ) (D i).a),
          z.val=Real.exp (-a) ∧ (e i).symm (a,y)=(D i).b (z,y)) ∧
      Pairwise (fun i j=>Disjoint (e i).source (e j).source) ∧
      (∀ i,Disjoint (e i).source eOuter.source) ∧
      ∃ b>Real.log r,
        (∀ a≥b,IsClosed {q:Q | q∈eOuter.source ∧ a≤(eOuter q).1}) ∧
        ∀ a≥b,∀ c : I→ℝ,(∀ i,-Real.log (t i)<c i) →
          IsCompact (c30rTod5ActualLogStrictDeep eOuter a ∪ ⋃ i,c30rTod5ActualLogStrictDeep (e i) (c i))ᶜ := by
  classical
  intro Q I
  letI : T2Space Q := H.actualOutsideOrbitT2
  have parts := H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
    R.sectionSet R.mixed
  letI : Finite I := parts.1.to_subtype
  obtain ⟨r,hr,t,E,hE,sep,far,old⟩ :=
    the_unit_actual_deep_reference_count_on_the_original_orbit_space_produces_disjoint_open_product_charts_with_the_old_material_inverse_and_one_compact_remaining_core
      R onto D v usable K compact unique
  have rH : H.R<r := R.radius.trans hr
  have H0 : 0<H.R := H.selectedEnd.R₀_pos.trans H.beyond_original_radius
  have r0 : 0<r := H0.trans rH
  obtain ⟨eOuter,outerS,outerT,outerRead,_,_,b,hb,bc⟩ :=
    c30rTod5_the_actual_old_far_label_injection_has_its_own_exact_logarithmic_spherical_product H r rH
  have low (i : I) : 0<t i := (hE i).1.1
  have high (i : I) : t i<(D i).a := (hE i).1.2.trans (v i).property.2
  have logs (i : I) :=
    the_original_unit_counted_zero_time_reference_has_a_logarithmic_product_on_the_very_same_open_source_with_the_literal_old_physical_inverse_and_genuine_deep_closed_tails
      (D i) (t i) (low i) (high i) (E i) (hE i).2.2.1 (hE i).2.2.2
  choose e es et er ei ec using logs
  have same (i : I) : (e i).source=(D i).b '' {z | z.1.val<t i} :=
    (es i).trans (hE i).2.1
  refine ⟨r,hr,t,eOuter,e,outerS,outerT,outerRead,?_,?_,?_,b,hb,bc,?_⟩
  · intro i
    exact ⟨⟨low i,high i⟩,same i,et i,fun a A=>(ec i a A).1,ei i⟩
  · intro i j ne
    rw [es i,es j]
    exact sep ne
  · intro i
    rw [es i,outerS]
    have inclusion : {u:H.FarLabel | r<‖u.val‖} ⊆ {u:H.FarLabel | r≤‖u.val‖} :=
      fun z hz=>(show r<‖z.val‖ from hz).le
    exact (far i).mono_right (image_mono inclusion)
  intro a ba c hc
  let L : Set Q :=
    (c30rTod5ActualLogStrictDeep eOuter a ∪ ⋃ i,c30rTod5ActualLogStrictDeep (e i) (c i))ᶜ
  let C₀ : Set Q := (H.actualTailQuotient '' {u:H.FarLabel | r<‖u.val‖} ∪ ⋃ i,(E i).source)ᶜ
  have Cc : IsCompact C₀ := old
  let W : Set SpaceModel :=
    closedBall (0:SpaceModel) (Real.exp a)∩{x:SpaceModel | r≤‖x‖}
  have Wc : IsCompact W := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  letI : CompactSpace W := isCompact_iff_compactSpace.mp Wc
  let oldLabel (w : W) : H.FarLabel := ⟨w.val,rH.trans_le w.property.2⟩
  have oldLabelC : Continuous oldLabel := continuous_subtype_val.subtype_mk _
  let AF : Set Q := range (H.actualTailQuotient∘oldLabel)
  have AFc : IsCompact AF :=
    isCompact_range (H.actualTailQuotient_openEmbedding.continuous.comp oldLabelC)
  let B (i : I) : Set Q := (D i).b '' {z | Real.exp (-c i)≤z.1.val ∧ z.1.val≤t i}
  have small (i : I) : Real.exp (-c i)<t i :=
    (Real.lt_log_iff_exp_lt (low i)).mp (by linarith only [hc i])
  have Bc (i : I) : IsCompact (B i) :=
    (each_actual_compact_labelled_reference_in_the_original_orbit_space_has_closed_inner_tails_compact_physical_annuli_and_connected_open_deeper_sides_before_any_count
      (D i)).1 _ _ (Real.exp_pos _) (small i).le (high i)
  have Cwhole : IsCompact ((C₀ ∪ AF) ∪ ⋃ i,B i) :=
    (Cc.union AFc).union (isCompact_iUnion Bc)
  have Lclosed : IsClosed L :=
    ((c30rTod5_own_log_strict_deep_open eOuter a).union
      (isOpen_iUnion fun i=>c30rTod5_own_log_strict_deep_open (e i) (c i))).isClosed_compl
  apply Cwhole.of_isClosed_subset Lclosed
  intro q hq
  by_cases qC : q∈C₀
  · exact Or.inl (Or.inl qC)
  have whereQ : q∈H.actualTailQuotient '' {u:H.FarLabel | r<‖u.val‖} ∪ ⋃ i,(E i).source := by
    simpa only [C₀,mem_compl_iff,not_not] using qC
  rcases whereQ with qA|qI
  · obtain ⟨z,zr,rfl⟩ := qA
    have Z : H.actualTailQuotient z∈eOuter.source := outerS.symm ▸ ⟨z,zr,rfl⟩
    have za : ¬a<(eOuter (H.actualTailQuotient z)).1 := fun h=>hq (Or.inl ⟨Z,h⟩)
    have zlog : Real.log ‖z.val‖≤a := (outerRead z zr).1 ▸ le_of_not_gt za
    have zexp : ‖z.val‖≤Real.exp a := (Real.log_le_iff_le_exp (H0.trans z.property)).mp zlog
    have rz' : r≤‖z.val‖ := (show r<‖z.val‖ from zr).le
    have zw : z.val∈W :=
      ⟨by simpa only [mem_closedBall,dist_zero_right] using zexp,rz'⟩
    exact Or.inl (Or.inr ⟨⟨z.val,zw⟩,rfl⟩)
  · obtain ⟨i,qi⟩ := mem_iUnion.mp qI
    have qS : q∈(e i).source := (es i).symm ▸ qi
    have qdep : -Real.log (t i)<(e i q).1 := by
      have W := (e i).map_source qS
      rw [et i] at W
      exact W.1
    have qhi : (e i q).1≤c i := le_of_not_gt (fun h=>hq (Or.inr (mem_iUnion.mpr ⟨i,qS,h⟩)))
    obtain ⟨z,zE,zq⟩ := ei i (e i q).1 qdep (e i q).2
    have zlo : Real.exp (-c i)≤z.val := by rw [zE]; exact Real.exp_le_exp.mpr (neg_le_neg qhi)
    have zhi : z.val≤t i := by
      rw [zE]
      exact ((Real.lt_log_iff_exp_lt (low i)).mp (by linarith only [qdep])).le
    have real : (D i).b (z,(e i q).2)=q := zq.symm.trans ((e i).left_inv qS)
    exact Or.inr (mem_iUnion.mpr ⟨i,(z,(e i q).2),⟨zlo,zhi⟩,real⟩)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_original_unit_count_supplies_one_AF_and_all_original_inner_logs_with_late_compact_physical_core
