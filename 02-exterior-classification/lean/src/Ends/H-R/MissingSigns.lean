import C30RSeatEndsOriginalOriginAtlas
open Set Function Topology Filter
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private theorem invariant_split {X:Type*}[TopologicalSpace X](P:ℝ→X→X)(ct:Continuous (fun a:ℝ×X=>P a.1 a.2))
    (idP:∀x,P 0 x=x)(A B:Set X)(ca:IsClosed A)(cb:IsClosed B)(sep:Disjoint A B)
    (invariant:∀t x,P t x∈A∪B↔x∈A∪B):
    ∀t x,x∈A→P t x∈A:=by
  intro t x xa
  let f:=fun s:ℝ=>P s x
  have fc:Continuous f:=ct.comp (continuous_id.prodMk continuous_const)
  have inside(s):f s∈A∪B:=(invariant s x).mpr (Or.inl xa)
  have complement:(f ⁻¹' A)ᶜ=f ⁻¹' B:=by
    ext s
    exact ⟨fun h=>(inside s).resolve_left h,fun h u=>disjoint_left.mp sep u h⟩
  have cl:IsClopen (f ⁻¹' A):=⟨ca.preimage fc,isClosed_compl_iff.mp (complement ▸ cb.preimage fc)⟩
  have base:(0:ℝ)∈f ⁻¹' A:=by change P 0 x∈A;rw [idP];exact xa
  exact (show t∈f ⁻¹' A by rw [cl.eq_univ ⟨0,base⟩];exact mem_univ _)

/-- The missing-origin complement already obtained from the real R20 chart is
the disjoint union of two ACTUAL sign-pure, compact stationary-invariant sets.
No compactness, preservation of sign, common period or completed origin is
assumed. Applies also when either sign is empty. -/
theorem the_true_closed_complement_of_an_original_open_bifurcation_atlas_splits_into_two_compact_invariant_ordinary_signs
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(ct:Continuous (fun a:ℝ×edgeOf R.sectionSet=>P a.1 a.2))
    (idP:∀x,P 0 x=x)(U:Set (edgeOf R.sectionSet))(uo:IsOpen U)
    (db:∀x:edgeOf R.sectionSet,x.val.point∈H.HplusClosed∩H.HminusClosed→x∈U)
    (iv:∀s x,P s x∈U↔x∈U):
    ∃K:Bool→Set (edgeOf R.sectionSet),Uᶜ=K true∪K false ∧ Disjoint (K true) (K false) ∧
      ∀b,IsCompact (K b) ∧ (∀t x,x∈K b→P t x∈K b) ∧ ∀x∈K b,x.val.point∈(if b then H.Hplus else H.Hminus):=by
  classical
  let E:=edgeOf R.sectionSet
  let q:=fun x:E=>x.val.point
  have qc:Continuous q:=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
  let plus:=Uᶜ∩q ⁻¹' H.HplusClosed
  let minus:=Uᶜ∩q ⁻¹' H.HminusClosed
  have cp:IsClosed plus:=uo.isClosed_compl.inter ((show IsClosed H.HplusClosed from isClosed_frontier).preimage qc)
  have cm:IsClosed minus:=uo.isClosed_compl.inter ((show IsClosed H.HminusClosed from isClosed_frontier).preimage qc)
  have cover:Uᶜ=plus∪minus:=by
    ext x;constructor
    · intro h
      rcases the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R x.val x.property with a|b
      · exact Or.inl ⟨h,a⟩
      · exact Or.inr ⟨h,b⟩
    · rintro (h|h);exact h.1;exact h.1
  have sep:Disjoint plus minus:=disjoint_left.mpr (fun x a b=>a.1 (db x ⟨a.2,b.2⟩))
  have stable:∀t x,P t x∈plus∪minus↔x∈plus∪minus:=by intro t x;rw [←cover];exact (iv t x).not
  let K:=fun b:Bool=>if b then plus else minus
  let _ : CompactSpace E:=isCompact_iff_compactSpace.mp R.mixed.1
  obtain ⟨k,mk,_⟩:=the_same_actual_finite_edge_has_one_signed_phase_family_with_no_ordinary_positive_return_and_real_double_feet R
  refine ⟨K,cover,sep,?_⟩
  intro b
  cases b
  · have st:∀t x,P t x∈minus∪plus↔x∈minus∪plus:=by simpa only [union_comm minus plus] using stable
    refine ⟨cm.isCompact,invariant_split P ct idP minus plus cm cp sep.symm st,?_⟩
    intro x hx
    have notp:x.val.point∉H.HplusClosed:=fun p=>hx.1 (db x ⟨p,hx.2⟩)
    have nd:x.val.point∉H.HplusClosed∩H.HminusClosed:=fun both=>notp both.1
    have sg:(k x).1=false:=by cases h:(k x).1; rfl; exact (notp ((mk x).2.1.mp h)).elim
    have raw:=(mk x).2.2.2 nd
    rw [sg] at raw
    exact ⟨H.horizonTimeReverse_future_horizon ▸ raw.1.1,H.horizonTimeReverse_chronoFuture ▸ raw.1.2⟩
  · refine ⟨cp.isCompact,invariant_split P ct idP plus minus cp cm sep stable,?_⟩
    intro x hx
    have nd:x.val.point∉H.HplusClosed∩H.HminusClosed:=fun both=>hx.1 (db x both)
    have sg:(k x).1=true:=(mk x).2.1.mpr hx.2
    have raw:=(mk x).2.2.2 nd
    rw [sg] at raw;exact raw.1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_closed_complement_of_an_original_open_bifurcation_atlas_splits_into_two_compact_invariant_ordinary_signs
