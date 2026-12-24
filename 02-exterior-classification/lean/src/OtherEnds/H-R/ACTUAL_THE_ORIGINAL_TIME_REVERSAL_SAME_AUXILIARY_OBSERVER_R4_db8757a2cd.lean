import TOD6_ACTUAL_TIME_REVERSE_HORIZON_AND_RAY_REGION
import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_PHASE_FUTURE_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤:ENat):WithTop ENat) M]
  [IsManifold CutModel ((⊤:ENat):WithTop ENat) S]

def originalVisibleHorizonReversePhase {N:Type*} (v:OriginalHorizonPhase N) : OriginalHorizonPhase N :=
  ⟨(v.raw.1,-v.raw.2)⟩

omit [IsManifold STModel ((⊤:ENat):WithTop ENat) M] in
theorem other_end_actual_phase_time_reversal_is_continuous_in_the_genuine_original_tangent_phase_topology :
    Continuous (@originalVisibleHorizonReversePhase M) := by
  apply continuous_def.mpr
  intro U hU p
  let A:={q:GeodesicState // q.1∈(extChartAt STModel p).target}
  let rev:=fun z:A => (⟨(z.val.1,-z.val.2),z.property⟩:A)
  have hc : Continuous rev :=
    ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_snd.comp continuous_subtype_val).neg).subtype_mk _
  have hpre : originalHorizonPhaseChartWrite p ⁻¹' (originalVisibleHorizonReversePhase ⁻¹' U)=
      rev ⁻¹' (originalHorizonPhaseChartWrite p ⁻¹' U) := by
    ext z
    change originalVisibleHorizonReversePhase (originalHorizonPhaseChartWrite p z)∈U ↔ originalHorizonPhaseChartWrite p (rev z)∈U
    have he : originalVisibleHorizonReversePhase (originalHorizonPhaseChartWrite p z)=originalHorizonPhaseChartWrite p (rev z) := by
      let C:SpaceTimeModel→L[ℝ]SpaceTimeModel:=mfderiv STModel STModel (extChartAt STModel p).symm z.val.1
      let h:=congrArg (fun w:SpaceTimeModel => (⟨((extChartAt STModel p).symm z.val.1,w)⟩:OriginalHorizonPhase M)) (C.map_neg z.val.2).symm
      exact h
    rw [he]
  rw [hpre]
  exact (hU p).preimage hc

theorem other_end_actual_original_normalized_null_acceleration_is_even_under_velocity_reversal
    (G:Cov2) (A:SpaceTimeModel→ChartBilinear) (x v:SpaceTimeModel) :
    horizonNullAuxiliarySpeedCorrection G A x (-v)= -(horizonNullAuxiliarySpeedCorrection G A x v) ∧
    (horizonNullNormalizedField G A (x,-v)).2=(horizonNullNormalizedField G A (x,v)).2 := by
  have hf : horizonNullAuxiliarySpeedCorrection G A x (-v)= -(horizonNullAuxiliarySpeedCorrection G A x v) := by
    unfold horizonNullAuxiliarySpeedCorrection
    simp only [map_neg,neg_apply,neg_neg]
    ring
  refine ⟨hf,?_⟩
  change horizonNullAuxiliarySpeedCorrection G A x (-v) • (-v)-chartGamma G x (-v) (-v)=
    horizonNullAuxiliarySpeedCorrection G A x v • v-chartGamma G x v v
  rw [hf]
  simp only [neg_smul,smul_neg,map_neg,neg_apply,neg_neg]

theorem ClassificationInput.other_end_actual_reversing_the_original_unit_null_orbit_solves_the_same_native_equation_for_the_past_sheet
    (H:ClassificationInput (M:=M) (S:=S)) (O:(p:M)→TVec p) (B:Set M) (c:ℝ→M×SpaceTimeModel)
    (h:∀ t:ℝ,H.OriginalNormalizedNullAt O c t)
    (hu:∀ t:ℝ,(⟨c t⟩:OriginalHorizonPhase M)∈H.originalAuxUnitNullPhysicalPhase O B) :
    let d:=fun s:ℝ => (originalVisibleHorizonReversePhase (⟨c (-s)⟩:OriginalHorizonPhase M)).raw
    (∀ t:ℝ,H.horizonTimeReverse.OriginalNormalizedNullAt O d t) ∧
      ∀ t:ℝ,(⟨d t⟩:OriginalHorizonPhase M)∈H.horizonTimeReverse.originalAuxUnitNullPhysicalPhase O B := by
  dsimp only
  constructor
  · intro t
    have hn : HasDerivAt (fun s:ℝ => -s) (-1:ℝ) t := (hasDerivAt_id t).neg
    refine ⟨(h (-t)).1.comp (f:=fun s:ℝ => -s) continuous_neg.continuousAt,?_⟩
    intro p hp
    let q:=fun s:ℝ => phaseIn p (c s)
    let F:=horizonNullNormalizedField (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p)
    have hD : HasDerivAt q (F (q (-t))) (-t) := (h (-t)).2 p hp
    have hx₀ : HasDerivAt (fun s:ℝ => (q s).1) (F (q (-t))).1 (-t) :=
      (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt (-t) hD
    have hv₀ : HasDerivAt (fun s:ℝ => (q s).2) (F (q (-t))).2 (-t) :=
      (ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt (-t) hD
    have hX:=hx₀.scomp t hn
    have hV:=(hv₀.scomp t hn).neg
    have hE:= (other_end_actual_original_normalized_null_acceleration_is_even_under_velocity_reversal
      (coordTensor H.g p) (H.originalAuxiliaryNullMetric O p) (q (-t)).1 (q (-t)).2).2
    have hFlip (s:ℝ) : phaseIn p (originalVisibleHorizonReversePhase (⟨c (-s)⟩:OriginalHorizonPhase M)).raw=
        ((q (-s)).1,-(q (-s)).2) := by
      apply congrArg (fun w:SpaceTimeModel => ((q (-s)).1,w))
      exact (chartForward p (c (-s)).1).map_neg (c (-s)).2
    have hj : HasDerivAt (fun s:ℝ => ((q (-s)).1,-(q (-s)).2)) (-(q (-t)).2,(F (q (-t))).2) t := by
      have hJ':= hX.prodMk hV
      change HasDerivAt (fun s:ℝ => ((q (-s)).1,-(q (-s)).2))
        ((-1:ℝ) • (F (q (-t))).1,-((-1:ℝ) • (F (q (-t))).2)) t at hJ'
      rw [neg_one_smul,neg_one_smul,neg_neg] at hJ'
      exact hJ'
    have hRead : (-(q (-t)).2,(F (q (-t))).2)=F (phaseIn p (originalVisibleHorizonReversePhase (⟨c (-t)⟩:OriginalHorizonPhase M)).raw) := by
      rw [hFlip]
      exact congrArg (fun w:SpaceTimeModel => (-(q (-t)).2,w)) hE.symm
    exact (hj.congr_deriv hRead).congr_of_eventuallyEq (Filter.Eventually.of_forall hFlip)
  · intro t
    have hh:=hu (-t)
    change (c (-t)).1∈B ∧ horizon_auxiliary_observer_form (H.g (c (-t)).1) (O (c (-t)).1) (-(c (-t)).2) (-(c (-t)).2)=1 ∧
      H.g (c (-t)).1 (-(c (-t)).2) (-(c (-t)).2)=0 ∧ H.g (c (-t)).1 (-(c (-t)).2) (-H.timeDirection (c (-t)).1)≤0
    let b:=(c (-t)).1
    have hg (u v:TVec b):H.g b (-u) v= -(H.g b u v) := calc
      _ = H.g b v (-u) := (actualMetric_symmetry H.g H.lorentz b) _ _
      _ = -(H.g b v u) := (H.g b v).map_neg u
      _ = _ := congrArg Neg.neg ((actualMetric_symmetry H.g H.lorentz b) v u)
    let k:TVec b:=(c (-t)).2
    have hFlipMetric (u v:TVec b):H.g b (-u) (-v)=H.g b u v := (hg u (-v)).trans ((congrArg Neg.neg ((H.g b u).map_neg v)).trans (neg_neg _))
    refine ⟨hh.1,?_,?_,?_⟩
    · simpa only [map_neg,neg_apply,neg_neg] using hh.2.1
    · exact (hFlipMetric k k).trans hh.2.2.1
    · exact (hFlipMetric k (H.timeDirection b)).trans_le hh.2.2.2

end
end EMClassification
#print axioms EMClassification.other_end_actual_phase_time_reversal_is_continuous_in_the_genuine_original_tangent_phase_topology
#print axioms EMClassification.other_end_actual_original_normalized_null_acceleration_is_even_under_velocity_reversal
#print axioms EMClassification.ClassificationInput.other_end_actual_reversing_the_original_unit_null_orbit_solves_the_same_native_equation_for_the_past_sheet
