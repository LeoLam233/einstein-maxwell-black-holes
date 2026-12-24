import TOD4_S1_ACTUAL_TEMPORAL_COMPACT_AUXILIARY_UNIT_STATES
import TOD4_S1_ACTUAL_TEMPORAL_WIDENED_OBSERVER_CONES_R4

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

def actualS1AuxiliaryUnitFuture (G A : Cov2) (V : SpaceTimeModel→SpaceTimeModel)
    (K : Set SpaceTimeModel) : Set GeodesicState :=
  {z|z.1∈K ∧ chartB A z.1 z.2 z.2=1 ∧ ChartCausal G V z.1 z.2}

/-- The strict future sign is closed on the ambient causal
unit bundle because equality against the same true timelike
observer is impossible. Hence the unit velocities are compact
without imposing a Euclidean cap as additional data. -/
theorem actualS1_native_original_future_auxiliary_unit_bundle_compact
    (G A : Cov2) (V : SpaceTimeModel→SpaceTimeModel)
    (O K : Set SpaceTimeModel) (Kc : IsCompact K) (KO : K⊆O)
    (C : ChartCone G O V) (Gcont : ContinuousOn (chartB G) O)
    (Acont : ContinuousOn (chartB A) O)
    (Ap : ∀ x∈O,∀ u≠(0:SpaceTimeModel),0<chartB A x u u) :
    IsCompact (actualS1AuxiliaryUnitFuture G A V K) := by
  let S : Set GeodesicState := {z|z.1∈K ∧ chartB A z.1 z.2 z.2=1}
  have SC : IsCompact S := actualS1_auxiliary_unit_tangents_over_native_compact_are_compact
    A O K Kc KO Acont Ap
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp SC
  let x : S→SpaceTimeModel := fun z=>z.val.1
  let w : S→SpaceTimeModel := fun z=>z.val.2
  have XC : Continuous x := continuous_fst.comp continuous_subtype_val
  have WC : Continuous w := continuous_snd.comp continuous_subtype_val
  have XO : MapsTo x univ O := fun z _=>KO z.property.1
  have Q : Continuous (fun z=>chartB G (x z) (w z) (w z)) :=
    continuousOn_univ.mp (((Gcont.comp XC.continuousOn XO).clm_apply WC.continuousOn).clm_apply WC.continuousOn)
  have VC : Continuous (V∘x) := continuousOn_univ.mp (C.continuous.comp XC.continuousOn XO)
  have P : Continuous (fun z=>chartB G (x z) (w z) (V (x z))) :=
    continuousOn_univ.mp (((Gcont.comp XC.continuousOn XO).clm_apply WC.continuousOn).clm_apply VC.continuousOn)
  let E : Set S := {z | chartB G (x z) (w z) (w z)≤0}∩{z|chartB G (x z) (w z) (V (x z))≤0}
  have Ec : IsCompact E := ((isClosed_le Q continuous_const).inter (isClosed_le P continuous_const)).isCompact
  have Eq : (Subtype.val : S→GeodesicState) '' E=actualS1AuxiliaryUnitFuture G A V K := by
    ext z
    constructor
    · rintro ⟨w,W,rfl⟩
      have w0 : w.val.2≠0 := by
        intro X
        have U := w.property.2
        rw [X,map_zero] at U
        exact zero_ne_one U
      refine ⟨w.property.1,w.property.2,W.1,?_⟩
      exact lt_of_le_of_ne W.2 (C.pair_ne_zero (KO w.property.1) w0 W.1 (C.time _ (KO w.property.1)))
    · intro Z
      exact ⟨⟨z,⟨Z.1,Z.2.1⟩⟩,⟨Z.2.2.1,Z.2.2.2.le⟩,rfl⟩
  exact Eq ▸ Ec.image continuous_subtype_val

/-- A native open widened phase condition includes both the true
future sign and a strict auxiliary speed floor. -/
def actualS1TemporalWiderFastRegion (G A : Cov2) (V : SpaceTimeModel→SpaceTimeModel)
    (δ : ℝ) (O : Set SpaceTimeModel) : Set GeodesicState :=
  {z|z.1∈O ∧
    actualS1WidenedObserverConeForm (chartB G z.1) (V z.1) δ z.2 z.2<0 ∧
    actualS1WidenedObserverConeForm (chartB G z.1) (V z.1) δ z.2 (V z.1)<0 ∧
    1/4<chartB A z.1 z.2 z.2}

theorem actualS1_native_wider_future_unit_phase_open_and_contains_original
    (G A : Cov2) (V : SpaceTimeModel→SpaceTimeModel)
    (O K : Set SpaceTimeModel) (Oo : IsOpen O) (KO : K⊆O)
    (C : ChartCone G O V) (Gcont : ContinuousOn (chartB G) O)
    (Acont : ContinuousOn (chartB A) O) (δ : ℝ) (δ0 : 0<δ)
    (Aeq : ∀ x∈O,chartB A x=horizon_auxiliary_observer_form (chartB G x) (V x)) :
    IsOpen (actualS1TemporalWiderFastRegion G A V δ O) ∧
      actualS1AuxiliaryUnitFuture G A V K⊆actualS1TemporalWiderFastRegion G A V δ O := by
  let W := fun z : GeodesicState=>chartB G z.1 z.2 z.2-δ*chartB A z.1 z.2 z.2
  let J := fun z : GeodesicState=>chartB G z.1 z.2 (V z.1)-δ*chartB A z.1 z.2 (V z.1)
  have eq (z : GeodesicState) (Z : z.1∈O) :
      actualS1WidenedObserverConeForm (chartB G z.1) (V z.1) δ z.2 z.2=W z ∧
      actualS1WidenedObserverConeForm (chartB G z.1) (V z.1) δ z.2 (V z.1)=J z := by
    simp only [W,J,Aeq z.1 Z]
    exact ⟨rfl,rfl⟩
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro z Z
    have Oz : z.1∈O := Z.1
    have GCz := (Gcont.continuousAt (Oo.mem_nhds Oz)).comp continuous_fst.continuousAt
    have ACz := (Acont.continuousAt (Oo.mem_nhds Oz)).comp continuous_fst.continuousAt
    have VCz := (C.continuous.continuousAt (Oo.mem_nhds Oz)).comp continuous_fst.continuousAt
    have S' := (ACz.clm_apply continuous_snd.continuousAt).clm_apply continuous_snd.continuousAt
    have T : ContinuousAt W z :=
      ((GCz.clm_apply continuous_snd.continuousAt).clm_apply continuous_snd.continuousAt).sub
        (continuousAt_const.mul S')
    have T' : ContinuousAt J z :=
      ((GCz.clm_apply continuous_snd.continuousAt).clm_apply VCz).sub
        (continuousAt_const.mul ((ACz.clm_apply continuous_snd.continuousAt).clm_apply VCz))
    have ZW : W z<0 := (eq z Oz).1 ▸ Z.2.1
    have ZJ : J z<0 := (eq z Oz).2 ▸ Z.2.2.1
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually (Oo.eventually_mem Oz),
      T.tendsto.eventually (Iio_mem_nhds ZW),
      T'.tendsto.eventually (Iio_mem_nhds ZJ),
      S'.tendsto.eventually (Ioi_mem_nhds Z.2.2.2)] with y Y F Q U
    exact ⟨Y,(eq y Y).1.symm ▸ F,(eq y Y).2.symm ▸ Q,U⟩
  · intro z Z
    have X := KO Z.1
    have hU : horizon_auxiliary_observer_form (chartB G z.1) (V z.1) z.2 z.2=1 := by
      rw [←Aeq z.1 X]
      exact Z.2.1
    have T := actualS1_widened_same_auxiliary_unit_cone_has_strict_margin
      (chartB G z.1) (V z.1) z.2 δ δ0 Z.2.2.1 hU
    have Q := actualS1_widened_observer_preserves_same_future_sign (chartB G z.1)
      (C.metric _ X).2.2 (V z.1) z.2 (C.time _ X) δ δ0.le
    refine ⟨X,T.2,Q.2.mpr Z.2.2.2,?_⟩
    rw [Z.2.1]
    norm_num

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_native_original_future_auxiliary_unit_bundle_compact
#print axioms EMClassification.Tod4.actualS1_native_wider_future_unit_phase_open_and_contains_original