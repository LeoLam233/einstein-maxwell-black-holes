import integration_tod3.RecoveryActualPuncturedHomeomorphism

/-! A level sphere can be moved arbitrarily far out on the same
physical cylinder so it misses all actual preimages of the finite
candidate punctures. The compact slab has only finitely many such
preimages, by the actual local inverse of the same development. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Topology
open scoped Topology
noncomputable section

theorem actual_finite_center_preimages_on_compact {M : Type*} [TopologicalSpace M] [T2Space M]
    (Y : M→SpaceModel) (LY : IsLocalHomeomorph Y)
    (K : Set M) (Kc : IsCompact K) (P : Set SpaceModel) (Pf : P.Finite) :
    (K ∩ Y ⁻¹' P).Finite := by
  have each (a : SpaceModel) : (K ∩ Y ⁻¹' {a}).Finite := by
    have loc (x : M) (_ : x∈Y ⁻¹' {a}) :
        ∃ F : OpenPartialHomeomorph M SpaceModel,x∈F.source ∧ F=Y := by
      obtain ⟨F,hF,E⟩ := LY x
      exact ⟨F,hF,E.symm⟩
    have dis : IsDiscrete (Y ⁻¹' {a}) :=
      IsDiscrete.of_openPartialHomeomorph Y subset_rfl loc
    exact (Kc.of_isClosed_subset (Kc.isClosed.inter (isClosed_singleton.preimage LY.continuous))
      inter_subset_left).finite (dis.mono inter_subset_right)
  apply (Pf.biUnion (fun a _=>each a)).subset
  rintro x ⟨hx,px⟩
  exact mem_iUnion₂.mpr ⟨Y x,px,hx,rfl⟩

theorem actual_choose_cut_beyond_avoiding_center_preimages
    {M Ω : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace Ω] [CompactSpace Ω]
    (Y : M→SpaceModel) (LY : IsLocalHomeomorph Y) (P : Set SpaceModel) (Pf : P.Finite)
    (cyl : ℝ×Ω→M) (height : M→ℝ) (S : ℝ)
    (cont : ContinuousOn cyl (Icc S (S+1) ×ˢ (univ : Set Ω)))
    (radial : ∀ s∈Icc S (S+1),∀ z,height (cyl (s,z))=s) :
    ∃ s∈Ioo S (S+1),∀ z,Y (cyl (s,z))∉P := by
  let K : Set M := cyl '' (Icc S (S+1) ×ˢ (univ : Set Ω))
  have Kc : IsCompact K := (isCompact_Icc.prod isCompact_univ).image_of_continuousOn cont
  let E : Set ℝ := height '' (K ∩ Y ⁻¹' P)
  have Ef : E.Finite := (actual_finite_center_preimages_on_compact Y LY K Kc P Pf).image _
  have ed : Dense Eᶜ := Ef.countable.dense_compl ℝ
  have J : (Ioo S (S+1)).Nonempty := ⟨S+1/2,by constructor <;> linarith⟩
  obtain ⟨s,hs,he⟩ := ed.inter_open_nonempty (Ioo S (S+1)) isOpen_Ioo J
  refine ⟨s,hs,?_⟩
  intro z h
  have hsc : s∈Icc S (S+1) := ⟨hs.1.le,hs.2.le⟩
  have hk : cyl (s,z)∈K := ⟨(s,z),⟨hsc,trivial⟩,rfl⟩
  exact he ⟨cyl (s,z),⟨hk,h⟩,radial s hsc z⟩

#print axioms actual_finite_center_preimages_on_compact
#print axioms actual_choose_cut_beyond_avoiding_center_preimages
end
end EMClassification.Tod3.Recovery
