import TOD6_OTHER_END_ACTUAL_ANY_TWO_GENUINE_FUTURE_NULL_HORIZON_ORBITS_AT_ONE_VISIBLE_EVENT_HAVE_POSITIVELY_PROPORTIONAL_PHYSICAL_VELOCITIES_AND_THE_IDENTICAL_OBSERVER_NORMALIZED_GENERATOR_R2
import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_PHASE_FUTURE_R2
import TOD6_HORIZON_ACTUAL_ORIGINAL_CUT_MINIMAL_TRICHOTOMY_R4
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
/-- Original unit normalization removes precisely the positive scalar ambiguity of
a true future generator through a visible smooth point. Only the actual
frame clocks through the two points are differentiated. -/
theorem ClassificationInput.other_end_actual_two_original_unit_null_phases_at_one_visible_ordinary_horizon_event_are_equal
    (H:ClassificationInput (M:=M) (S:=S)) (O:(p:M)→TVec p) (B:Set M)
    (x y:OriginalHorizonPhase M) (hx:x∈H.originalAuxUnitNullPhysicalPhase O B)
    (hy:y∈H.originalAuxUnitNullPhysicalPhase O B) (h₀:x.raw.1=y.raw.1)
    (hP:x.raw.1∈H.HplusClosed) (hI:x.raw.1∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (c d:ℝ→M) (hc:c 0=x.raw.1) (hd:d 0=y.raw.1) (hcC:ContinuousAt c 0) (hdC:ContinuousAt d 0)
    (hcH:∀ᶠ t:ℝ in 𝓝 0,c t∈H.HplusClosed) (hdH:∀ᶠ t:ℝ in 𝓝 0,d t∈H.HplusClosed)
    (hDc:HasDerivAt (fun t:ℝ => (extChartAt STModel x.raw.1) (c t))
      (chartForward x.raw.1 x.raw.1 x.raw.2) 0)
    (hDd:HasDerivAt (fun t:ℝ => (extChartAt STModel y.raw.1) (d t))
      (chartForward y.raw.1 y.raw.1 y.raw.2) 0) : x=y := by
  obtain ⟨⟨p,k⟩⟩:=x
  obtain ⟨⟨q,l⟩⟩:=y
  change p=q at h₀
  subst q
  have hF:=(H.original_aux_unit_null_physical_phase_future O B _ hx).2
  have hJ:=(H.original_aux_unit_null_physical_phase_future O B _ hy).2
  obtain ⟨⟨a,ha,hk⟩,_⟩:=H.other_end_actual_any_two_genuine_future_horizon_velocities_at_the_same_visible_event_are_on_the_same_positive_physical_line
    p hP hI k l hx.2.2.1 hy.2.2.1 hF hJ c d hc hd hcC hdC hcH hdH hDc hDd
  let A:=horizon_auxiliary_observer_form (H.g p) (O p)
  have h₁ : A k k=1 := hx.2.1
  have h₂ : A l l=1 := hy.2.1
  have hScaled : A (a • l) (a • l)=a*(a*(A l l)) := by
    simp only [map_smul,smul_apply,smul_eq_mul]
  have hReal : a*(a*(A l l))=1 :=
    hScaled.symm.trans ((congrArg (fun v:TVec p => A v v) hk).symm.trans h₁)
  have hSq : a*(a*1)=1 := (congrArg (fun q:ℝ => a*(a*q)) h₂).symm.trans hReal
  have hprod : (a-1)*(a+1)=0 := by nlinarith only [hSq]
  have hNeg : a+1≠0 := by linarith only [ha]
  have ha₁ : a=1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hNeg)
  have hkl : k=l := hk.trans ((congrArg (fun r:ℝ => r • (l:TVec p)) ha₁).trans (one_smul ℝ (l:TVec p)))
  exact congrArg (fun v:SpaceTimeModel => (⟨(p,v)⟩:OriginalHorizonPhase M)) hkl

/-- A compact invariant family of the true normalized original horizon flow
has a single-valued *physical* inverse above its image, with closed projection.
No base injectivity or global frame selection was supplied. -/
theorem ClassificationInput.other_end_actual_compact_ordinary_unit_phase_flow_has_injective_closed_spacetime_projection
    [T2Space M] (H:ClassificationInput (M:=M) (S:=S))
    (O:(p:M)→TVec p) (B:Set M) (A:Set (OriginalHorizonPhase M)) (hA:IsCompact A)
    (hUnit:A⊆H.originalAuxUnitNullPhysicalPhase O B)
    (flow:A→ℝ→A) (hId:∀ x:A,flow x 0=x)
    (hFlow:∀ x:A,H.OriginalNormalizedNullAt O (fun s:ℝ => (flow x s).val.raw) 0)
    (hHP:∀ x:A,x.val.raw.1∈H.HplusClosed ∧ x.val.raw.1∈chronoFuture H.g H.timeDirection H.saturatedEnd) :
    let b:=fun x:A => x.val.raw.1
    Continuous b ∧ Injective b ∧ IsClosedMap b ∧ IsCompact (range b) := by
  let b:=fun x:A => x.val.raw.1
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have hb : Continuous b := original_horizon_phase_base_continuous.comp continuous_subtype_val
  let c:=fun (x:A) (s:ℝ) => b (flow x s)
  have hBase (x:A) : c x 0=b x := congrArg b (hId x)
  have hV (x:A) : HasDerivAt (fun s:ℝ => (extChartAt STModel (b x)) (c x s))
      (chartForward (b x) (b x) x.val.raw.2) 0 := by
    have hp : (flow x 0).val.raw.1∈(extChartAt STModel (b x)).source := by
      rw [hId]
      exact mem_extChartAt_source (b x)
    have h:=((hFlow x).2 (b x) hp).fst
    change HasDerivAt (fun s:ℝ => (extChartAt STModel (b x)) (c x s))
      (chartForward (b x) (flow x 0).val.raw.1 (flow x 0).val.raw.2) 0 at h
    rw [hId] at h
    exact h
  have hInj : Injective b := by
    intro x y hxy
    apply Subtype.ext
    exact H.other_end_actual_two_original_unit_null_phases_at_one_visible_ordinary_horizon_event_are_equal O B
      x.val y.val (hUnit x.property) (hUnit y.property) hxy (hHP x).1 (hHP x).2 (c x) (c y)
      (hBase x) (hBase y) (hFlow x).1 (hFlow y).1
      (Filter.Eventually.of_forall (fun s => (hHP (flow x s)).1))
      (Filter.Eventually.of_forall (fun s => (hHP (flow y s)).1)) (hV x) (hV y)
  exact ⟨hb,hInj,fun s hs => (hs.isCompact.image hb).isClosed,isCompact_range hb⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_two_original_unit_null_phases_at_one_visible_ordinary_horizon_event_are_equal
#print axioms EMClassification.ClassificationInput.other_end_actual_compact_ordinary_unit_phase_flow_has_injective_closed_spacetime_projection
