import integration_tod3.RecoveryActualRoundGlobalProduct
import DOC_ACTUAL_UNIT_SPHERE_LIFT_R2
import integration_tod3.RecoveryActualOuterChordEstimate

/-! The actual ADM test chart already is one whole spherical band. Use the
literal native exterior chart, not a new chart with another angular rotation
or additional seam. This is equally true when the physical chart has been
reflected to register the original Hodge orientation. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4
open scoped Topology
noncomputable section

theorem kn_actual_one_whole_original_harmonic_ADM_chart_gives_its_own_convex_logarithmic_spherical_band_without_any_change_of_its_spatial_coordinates
    {Q : Type*} [TopologicalSpace Q] (e : OpenPartialHomeomorph Q SpaceModel)
    (R : ℝ) (R0 : 0 ≤ R) (target : e.target = {y : SpaceModel | R < ‖y‖}) :
    Convex ℝ (actualRecoveryLogRadiusInterval R) ∧
      ∃ band : e.source ≃ₜ actualRecoveryLogRadiusInterval R × ActualEndUnitSphere,
        ∀ q : e.source,(band q).1.val = Real.log ‖e q.val‖ ∧
          (band q).2.val = Real.exp (-Real.log ‖e q.val‖) • e q.val := by
  have convexBand : Convex ℝ (actualRecoveryLogRadiusInterval R) := by
    by_cases z : R = 0
    · rw [z,actual_recovery_round_log_two_ranges.1]
      exact convex_univ
    · have Rp : 0 < R := lt_of_le_of_ne R0 (Ne.symm z)
      have interval : actualRecoveryLogRadiusInterval R = Ioi (Real.log R) := by
        ext r
        change R < Real.exp r ↔ Real.log R < r
        simpa only [Real.exp_log Rp] using
          (Real.exp_lt_exp : Real.exp (Real.log R) < Real.exp r ↔ Real.log R < r)
      rw [interval]
      exact convex_Ioi _
  have same : e.target = actualRecoveryRadialExterior 0 R := by
    rw [target]
    ext y
    change R < ‖y‖ ↔ R < dist y 0
    rw [dist_zero_right]
  let raw : e.source ≃ₜ actualRecoveryRadialExterior 0 R :=
    e.toHomeomorphSourceTarget.trans (Homeomorph.setCongr same)
  have read (q : e.source) : (raw q).val = e q.val := rfl
  have positive (q : e.source) : 0 < ‖e q.val‖ := by
    have h := e.map_source q.property
    rw [target] at h
    exact R0.trans_lt h
  have radius (q : e.source) : dist (e q.val) 0 = Real.exp (Real.log ‖e q.val‖) := by
    rw [dist_zero_right,Real.exp_log (positive q)]
  obtain ⟨b,eq⟩ := actual_recovery_one_global_round_product_same_coordinates
    (fun q : e.source => e q.val) (fun q=>Real.log ‖e q.val‖) 0 R R0 raw read radius
  refine ⟨convexBand,b,?_⟩
  intro q
  simpa only [sub_zero] using eq q

/-- Re-use the very same ADM points as one open product for the compact cap.
A genuine closed farther Cartesian tail stays closed after the logarithmic
readout. The chart in the metric/Maxwell atlas remains the given e. -/
theorem kn_actual_the_whole_selected_original_ADM_chart_gives_its_own_open_spherical_product_with_the_same_true_closed_deep_tails
    {Q : Type*} [TopologicalSpace Q] (e : OpenPartialHomeomorph Q SpaceModel)
    (R : ℝ) (Rp : 0 < R) (target : e.target = {y : SpaceModel | R < ‖y‖})
    (oldClosed : ∀ r>R,IsClosed {q : Q | q ∈ e.source ∧ r ≤ ‖e q‖}) :
    ∃ P : OpenPartialHomeomorph Q (ℝ × ActualEndUnitSphere),
      P.source=e.source ∧ P.target=Ioi (Real.log R) ×ˢ (univ : Set ActualEndUnitSphere) ∧
      (∀ q ∈ e.source,(P q).1=Real.log ‖e q‖ ∧ (P q).2.val=Real.exp (-Real.log ‖e q‖) • e q) ∧
      ∀ b>Real.log R,IsClosed {q : Q | q ∈ P.source ∧ b ≤ (P q).1} := by
  obtain ⟨_,h,hread⟩ :=
    kn_actual_one_whole_original_harmonic_ADM_chart_gives_its_own_convex_logarithmic_spherical_band_without_any_change_of_its_spatial_coordinates
      e R Rp.le target
  let O : Set (ℝ × ActualEndUnitSphere) := Ioi (Real.log R) ×ˢ (univ : Set ActualEndUnitSphere)
  have openO : IsOpen O := isOpen_Ioi.prod isOpen_univ
  have j : actualRecoveryLogRadiusInterval R = Ioi (Real.log R) := by
    ext r
    change R < Real.exp r ↔ Real.log R < r
    simpa only [Real.exp_log Rp] using
      (Real.exp_lt_exp : Real.exp (Real.log R) < Real.exp r ↔ Real.log R < r)
  let toLog : actualRecoveryLogRadiusInterval R ≃ₜ Ioi (Real.log R) := Homeomorph.setCongr j
  let w : e.source ≃ₜ O :=
    ((h.trans (toLog.prodCongr (Homeomorph.Set.univ ActualEndUnitSphere).symm)).trans
      (Homeomorph.Set.prod (Ioi (Real.log R)) (univ : Set ActualEndUnitSphere)).symm)
  have wRead (q : e.source) : (w q).val=((h q).1.val,(h q).2) := rfl
  let f : e.source → ℝ × ActualEndUnitSphere := fun q => (w q).val
  have emb : Topology.IsOpenEmbedding f := openO.isOpenEmbedding_subtypeVal.comp w.isOpenEmbedding
  let y : SpaceModel := (R+1) • endUnitAxis (0 : Ix3)
  have yout : R < ‖y‖ := by
    change R < ‖(R+1) • endUnitAxis (0 : Ix3)‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (add_pos Rp zero_lt_one),
      actual_recovery_end_axis_norm,mul_one]
    exact lt_add_one _
  have yt : y ∈ e.target := by rw [target];exact yout
  letI : Nonempty e.source := ⟨⟨e.symm y,e.map_target yt⟩⟩
  let T := emb.toOpenPartialHomeomorph f
  let I := e.open_source.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : e.source → Q)
  have sT : T.source=univ := emb.toOpenPartialHomeomorph_source _
  have tT : T.target=O := by
    rw [show T.target=range f from emb.toOpenPartialHomeomorph_target _]
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (w x).property
    · intro a
      exact ⟨w.symm ⟨y,a⟩,congrArg Subtype.val (w.apply_symm_apply ⟨y,a⟩)⟩
  have sI : I.source=univ := e.open_source.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _
  have iV (q : e.source) : I q=q.val :=
    congrFun (e.open_source.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply
      (Subtype.val : e.source → Q)) q
  have tI : I.target=e.source := by
    rw [show I.target=range (Subtype.val : e.source → Q) from
      e.open_source.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_target _]
    ext q
    exact ⟨fun ⟨p,hp⟩=>hp ▸ p.property,fun hp=>⟨⟨q,hp⟩,rfl⟩⟩
  let P := I.symm.trans T
  have sP : P.source=e.source := by
    change I.target ∩ I.symm ⁻¹' T.source=e.source
    rw [tI,sT,preimage_univ,inter_univ]
  have tP : P.target=O := by
    change T.target ∩ T.symm ⁻¹' I.source=O
    rw [tT,sI,preimage_univ,inter_univ]
  have read (x : Q) (hx : x∈e.source) :
      (P x).1=Real.log ‖e x‖ ∧ (P x).2.val=Real.exp (-Real.log ‖e x‖) • e x := by
    let q : e.source := ⟨x,hx⟩
    have rq : I.symm x=q := by
      change I.symm q.val=q
      rw [← iV q]
      exact I.left_inv (sI.symm ▸ mem_univ q)
    have re : P x=(w q).val := by
      change T (I.symm x)=f q
      rw [rq]
      exact congrFun (emb.toOpenPartialHomeomorph_apply f) q
    rw [re,wRead]
    exact hread q
  refine ⟨P,sP,tP,read,?_⟩
  intro b bh
  have large : R < Real.exp b := by
    rw [← Real.exp_log Rp,Real.exp_lt_exp]
    exact bh
  have sets : {q : Q | q ∈ P.source ∧ b ≤ (P q).1} =
      {q : Q | q ∈ e.source ∧ Real.exp b ≤ ‖e q‖} := by
    rw [sP]
    ext q
    constructor
    · rintro ⟨hq,gt⟩
      have h := e.map_source hq
      rw [target] at h
      have hnorm : 0 < ‖e q‖ := Rp.trans h
      have ge : b ≤ Real.log ‖e q‖ := (read q hq).1 ▸ gt
      exact ⟨hq,by simpa only [Real.exp_log hnorm] using Real.exp_le_exp.mpr ge⟩
    · rintro ⟨hq,gt⟩
      have h := e.map_source hq
      rw [target] at h
      have hnorm : 0 < ‖e q‖ := Rp.trans h
      have ge : b ≤ Real.log ‖e q‖ := Real.exp_le_exp.mp (by rwa [Real.exp_log hnorm])
      exact ⟨hq,(read q hq).1.symm ▸ ge⟩
  rw [sets]
  exact oldClosed _ large

#print axioms kn_actual_the_whole_selected_original_ADM_chart_gives_its_own_open_spherical_product_with_the_same_true_closed_deep_tails
#print axioms kn_actual_one_whole_original_harmonic_ADM_chart_gives_its_own_convex_logarithmic_spherical_band_without_any_change_of_its_spatial_coordinates
end
end EMClassification.Tod3.Recovery
