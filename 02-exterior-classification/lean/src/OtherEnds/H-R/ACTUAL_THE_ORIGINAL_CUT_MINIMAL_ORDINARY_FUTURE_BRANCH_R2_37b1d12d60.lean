import TOD6_HORIZON_ACTUAL_ORIGINAL_CUT_MINIMAL_TRICHOTOMY_R4
import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_MINIMAL_FLOW_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

omit [T2Space M] in
/-- Restrict the *same* all-time ambient normalized unit flow to the
genuine compact invariant subset, then forget only the redundant subtype
tag. The image in the genuine marked bundle retains every phase. -/
theorem ClassificationInput.other_end_actual_physical_ordinary_minimal_phase_restriction_preserves_every_true_original_clock_and_unit_condition
    (H:ClassificationInput (M:=M) (S:=S)) (O:(p:M)→TVec p) (K:Set M)
    (T:Set (OriginalHorizonPhase M)) (hT:T⊆H.originalAuxUnitNullPhysicalPhase O K)
    (φ:StationaryFlow T) (hφ:∀ x:T,∀ t:ℝ,H.OriginalNormalizedNullAt O (fun s:ℝ => (φ.eval s x).val.raw) t)
    (L:Set T) (hL:IsCompact L) (hN:L.Nonempty) (hInv:∀ t:ℝ,MapsTo (φ.eval t) L L)
    (hPlus:∀ x∈L,x.val.raw.1∈H.Hplus) :
    let A:=((↑):T→OriginalHorizonPhase M) '' L
    IsCompact A ∧ A.Nonempty ∧ A⊆H.originalAuxUnitNullPhysicalPhase O K ∧
      (∀ x:A,x.val.raw.1∈H.HplusClosed ∧ x.val.raw.1∈chronoFuture H.g H.timeDirection H.saturatedEnd) ∧
      ∃ flow:A→ℝ→A,(∀ x:A,flow x 0=x) ∧
        (∀ x:A,∀ t:ℝ,H.OriginalNormalizedNullAt O (fun s:ℝ => (flow x s).val.raw) t) ∧
        ∀ x:A,∀ t:ℝ,∀ z:T,z.val=x.val → (flow x t).val=(φ.eval t z).val := by
  classical
  let A:=((↑):T→OriginalHorizonPhase M) '' L
  let pick:=fun (x:A) => Classical.choose x.property
  have hp (x:A) : pick x∈L ∧ (pick x).val=x.val := Classical.choose_spec x.property
  let flow:=fun (x:A) (t:ℝ) => (⟨(φ.eval t (pick x)).val,φ.eval t (pick x),hInv t (hp x).1,rfl⟩:A)
  refine ⟨hL.image continuous_subtype_val,hN.image _,?_,?_,flow,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact hT x.property
  · intro x
    have ht:=hPlus (pick x) (hp x).1
    rw [(hp x).2] at ht
    exact ht
  · intro x
    apply Subtype.ext
    change (φ.eval 0 (pick x)).val=x.val
    rw [φ.zero]
    exact (hp x).2
  · intro x t
    exact hφ (pick x) t
  · intro x t z he
    have hEq : pick x=z := Subtype.ext ((hp x).2.trans he.symm)
    change (φ.eval t (pick x)).val=(φ.eval t z).val
    rw [hEq]

/-- The branch is selected only *after* extracting the genuine minimal
limit from the original cut, tail, and causal comparison. The ordinary
future branch produces a compact raw marked family with its own all-time
dynamics; no continuous choice of generator or frame is postulated. -/
theorem ClassificationInput.other_end_actual_original_cut_trichotomy_recovers_the_compact_real_unit_phase_flow_on_its_ordinary_future_alternative
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (K : Set M) (hK : IsCompact K)
    (hV : ∀ p z, z ∈ (extChartAt STModel p).target → ContDiffAt ℝ ∞ (writtenTime O p) z)
    (hT : ∀ x ∈ K, H.g x (O x) (O x) < 0)
    (c : ℝ → M × SpaceTimeModel) (h : ∀ t > 0, H.OriginalNormalizedNullAt O c t)
    (hOrbit : ∀ t ≥ 0, (⟨c t⟩ : OriginalHorizonPhase M) ∈ H.originalAuxUnitNullPhysicalPhase O K)
    (hCl : ∀ t > 0, (c t).1 ∈ closure (range H.cut.inclusion))
    (hExterior : ∀ t > 0, (c t).1 ∈ closure H.outside) :
    let d:=fun s:ℝ => (⟨c s⟩:OriginalHorizonPhase M)
    let T:=horizonActualOneSidedPhaseTail d
    let b:=fun x:T => x.val.raw.1
    ∃ φ:StationaryFlow T,∃ L:Set T,IsCompact L ∧ L.Nonempty ∧
      (∀ s,MapsTo (φ.eval s) L L) ∧
      (∀ Q:Set T,IsCompact Q → Q.Nonempty → Q⊆L → (∀ s,MapsTo (φ.eval s) Q Q) → Q=L) ∧
      ((MapsTo b L H.Hplus ∧
        let A:=((↑):T→OriginalHorizonPhase M) '' L
        IsCompact A ∧ A.Nonempty ∧ A⊆H.originalAuxUnitNullPhysicalPhase O K ∧
        (∀ x:A,x.val.raw.1∈H.HplusClosed ∧ x.val.raw.1∈chronoFuture H.g H.timeDirection H.saturatedEnd) ∧
        ∃ flow:A→ℝ→A,(∀ x:A,flow x 0=x) ∧
          (∀ x:A,∀ t:ℝ,H.OriginalNormalizedNullAt O (fun s:ℝ => (flow x s).val.raw) t) ∧
          ∀ x:A,∀ t:ℝ,∀ z:T,z.val=x.val → (flow x t).val=(φ.eval t z).val) ∨
       MapsTo b L H.Hminus ∨ MapsTo b L (H.HplusClosed ∩ H.HminusClosed)) := by
  dsimp only
  obtain ⟨φ,_,hDyn,_,L,hL,hN,hInv,hMin,hAlt⟩:=
    H.original_cut_compact_null_limit_same_horizon_or_corner O K hK hV hT c h hOrbit hCl hExterior
  refine ⟨φ,L,hL,hN,hInv,hMin,?_⟩
  rcases hAlt with hp | hm | hc
  · left
    refine ⟨hp,?_⟩
    have hUnit:=(H.original_unit_null_actual_compact_minimal_flow O K hK hV hT c h hOrbit).1
    exact H.other_end_actual_physical_ordinary_minimal_phase_restriction_preserves_every_true_original_clock_and_unit_condition O K _ (fun x hx => hUnit x hx) φ hDyn L hL hN hInv (fun x hx => hp hx)
  · exact Or.inr (Or.inl hm)
  · exact Or.inr (Or.inr hc)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_physical_ordinary_minimal_phase_restriction_preserves_every_true_original_clock_and_unit_condition
#print axioms EMClassification.ClassificationInput.other_end_actual_original_cut_trichotomy_recovers_the_compact_real_unit_phase_flow_on_its_ordinary_future_alternative
