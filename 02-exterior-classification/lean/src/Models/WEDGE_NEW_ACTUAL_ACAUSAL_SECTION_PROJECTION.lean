import DOC_ACTUAL_CUT_PROJECTION_PROPER

/-! C30R L1931–1936 for the *new* original acausal cut S₁, not
the old input cut S₀. Its genuine projection is proper as soon
as it is closed and contains no chronologically comparable points
to its actual far end reference. -/
namespace EMClassification
open Set
open scoped Manifold ContDiff
noncomputable section
set_option autoImplicit false
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actual_new_section_orbit_shift_stays_compact
    (H:ClassificationInput (M:=M) (S:=S)) (x:SpaceModel) (hx:H.R<‖x‖)
    {p z:H.outside} {a b s:ℝ}
    (notAhead:¬Chronological H.g H.timeDirection (H.selectedEnd.ι x) p.val)
    (notBehind:¬Chronological H.g H.timeDirection p.val (H.selectedEnd.ι x))
    (before:Chronological H.g H.timeDirection (H.flow.eval a (H.selectedEnd.ι x)) z.val)
    (after:Chronological H.g H.timeDirection z.val (H.flow.eval b (H.selectedEnd.ι x)))
    (arrive:H.flow.eval s z.val=p.val) : s∈Icc (-b) (-a) := by
  let y := H.selectedEnd.ι x
  let γ : ℝ→M := fun t=>H.flow.eval t y
  have tail : y∈endTail H.selectedEnd.ι H.R := ⟨x,hx,rfl⟩
  have line : ∀ ⦃a b:ℝ⦄,a<b→Chronological H.g H.timeDirection (γ a) (γ b) := by
    intro a b ab
    exact actualStationaryLine_chronological H.g H.timeDirection H.flow H.T
      H.complete_generator y (H.futureGeneratorOnOriginalTailOrbit tail) ab
  constructor
  · by_contra n
    have s₀ : s+b<0 := by have hs := lt_of_not_ge n; linarith
    have E := H.stationary_chronological s after
    rw [arrive,←H.flow.add] at E
    have H₀ : Chronological H.g H.timeDirection (H.flow.eval (s+b) y) y := by
      have r := line s₀
      change Chronological H.g H.timeDirection (H.flow.eval (s+b) y) (H.flow.eval 0 y) at r
      rwa [H.flow.zero] at r
    exact notBehind (E.trans H₀)
  · by_contra n
    have s₀ : 0<s+a := by have hs := lt_of_not_ge n; linarith
    have E := H.stationary_chronological s before
    rw [←H.flow.add,arrive] at E
    have H₀ : Chronological H.g H.timeDirection y (H.flow.eval (s+a) y) := by
      have r := line s₀
      change Chronological H.g H.timeDirection (H.flow.eval 0 y) (H.flow.eval (s+a) y) at r
      rwa [H.flow.zero] at r
    exact notAhead (H₀.trans E)

theorem ClassificationInput.actual_new_original_section_projection_proper
    (H:ClassificationInput (M:=M) (S:=S)) (C:Set H.outside) (closedC:IsClosed C)
    (x:SpaceModel) (hx:H.R<‖x‖)
    (no_future:∀ p∈C,¬Chronological H.g H.timeDirection (H.selectedEnd.ι x) p.val)
    (no_past:∀ p∈C,¬Chronological H.g H.timeDirection p.val (H.selectedEnd.ι x)) :
    IsProperMap (fun p:C=>H.actualOrbitProjection p.val) := by
  let N := H.actualOutsideOpen
  let Q := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ((⊤ : ENat) : WithTop ENat) Q := H.actualOrbitIsManifold
  let _ : T2Space Q := H.actualOutsideOrbitT2
  let _ : SecondCountableTopology Q := H.actualOutsideOrbitSecondCountable
  let π : N→Q := H.actualOrbitProjection
  have hπ : Continuous π := H.actualOrbitProjection_smooth.continuous
  obtain ⟨t,_,e,_,hinv,coord,flow⟩ := H.actualSmoothAffineProduct
  let σ : Q→N := fun q=>e.symm (0,q)
  have hσ : Continuous σ := hinv.continuous.comp (continuous_const.prodMk continuous_id)
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hπ.comp continuous_subtype_val,?_⟩
  intro K hK
  have hσK : IsCompact (σ '' K) := hK.image hσ
  obtain ⟨a,b,bracket⟩ := H.actualFixedEndCompactBracket x hx (σ '' K) hσK
  have slab : IsCompact (e.symm '' (Icc (-b) (-a) ×ˢ K)) :=
    (isCompact_Icc.prod hK).image hinv.continuous
  have hB : IsCompact (C ∩ π ⁻¹' K) := by
    apply slab.of_isClosed_subset (closedC.inter (hK.isClosed.preimage hπ))
    rintro p ⟨hp,hq⟩
    have hq' : π p∈K := hq
    have hσq : σ (π p)∈σ '' K := ⟨π p,hq',rfl⟩
    have hv : e.symm (t p,π p)=p := by
      rw [←coord p]
      exact e.symm_apply_apply p
    have arrive : H.flow.eval (t p) (σ (π p)).val=p.val :=
      (flow (t p) (π p)).symm.trans (congrArg Subtype.val hv)
    have bound := H.actual_new_section_orbit_shift_stays_compact x hx (no_future p hp) (no_past p hp)
      (bracket _ hσq).1 (bracket _ hσq).2 arrive
    exact ⟨(t p,π p),⟨bound,hq'⟩,hv⟩
  have same : (Subtype.val : C→N) ⁻¹' (C ∩ π ⁻¹' K)=
      (fun p:C=>H.actualOrbitProjection p.val) ⁻¹' K := by
    ext p
    change (p.val∈C ∧ π p.val∈K)↔π p.val∈K
    exact and_iff_right p.property
  rw [←same]
  exact closedC.isClosedEmbedding_subtypeVal.isCompact_preimage hB

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_new_section_orbit_shift_stays_compact
#print axioms EMClassification.ClassificationInput.actual_new_original_section_projection_proper
