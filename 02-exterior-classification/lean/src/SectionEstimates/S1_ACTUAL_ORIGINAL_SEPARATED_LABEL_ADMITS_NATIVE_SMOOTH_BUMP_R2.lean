import HORIZON_ACTUAL_SMOOTH_CUTOFF_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

variable {M S L : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace L]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Pull back a genuine ambient bump on only one specified physical
label window, then extend it by zero on the separated space.
The same ambient event may carry two labels, but only the label in
this window is required to get value one. Each scalar has a smooth
ambient representative on a neighborhood of each individual label. -/
theorem ClassificationInput.actualS1_branch_supported_smooth_native_bump
    (H : ClassificationInput (M:=M) (S:=S)) (π : L → M) (πc : Continuous π)
    (V Q : Set L) (Vo : IsOpen V) (Qc : IsClosed Q) (QV : Q ⊆ V)
    (E : IsEmbedding (fun z : ↥V => π z)) (a : L) (A : a ∈ interior Q) :
    ∃ φ : L → ℝ, Continuous φ ∧ tsupport φ ⊆ Q ∧
      (∀ᶠ y in 𝓝 a,φ y=1) ∧ (∀ y,φ y∈Icc (0:ℝ) 1) ∧
      ∀ y,∃ b : M → ℝ,ContMDiff STModel 𝓘(ℝ) ∞ b ∧ φ=ᶠ[𝓝 y] b ∘ π := by
  classical
  let _ : T2Space M := H.hausdorff
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  let p : ↥V := ⟨a,QV (interior_subset A)⟩
  have W : (Subtype.val ⁻¹' interior Q : Set ↥V) ∈ 𝓝 p :=
    (isOpen_interior.preimage continuous_subtype_val).mem_nhds A
  rw [E.isInducing.nhds_eq_comap] at W
  obtain ⟨N,Nn,NQ⟩ := Filter.mem_comap.mp W
  obtain ⟨O,ON,Oo,AO⟩ := mem_nhds_iff.mp Nn
  obtain ⟨K,Kc,AK,KO⟩ := exists_compact_subset Oo AO
  obtain ⟨b,bS,_,bK,bA,bI⟩ := H.actualSmoothCompactCutoff
    (isClosed_singleton (x:=π a)) Kc (singleton_subset_iff.mpr AK)
  let φ := fun y=>if y∈V then b (π y) else 0
  have supQ : support φ ⊆ Q := by
    intro y Y
    by_cases VY : y∈V
    · have nz : b (π y) ≠ 0 := by simpa [φ,VY,Function.mem_support] using Y
      have BK : π y ∈ K := bK (subset_tsupport _ (Function.mem_support.mpr nz))
      exact interior_subset (NQ (show (⟨y,VY⟩ : ↥V) ∈ (fun z : ↥V => π z) ⁻¹' N from ON (KO BK)))
    · exact (Y (by simp [φ,VY])).elim
  have TS : tsupport φ ⊆ Q := closure_minimal supQ Qc
  have rep (y : L) : ∃ B : M → ℝ,ContMDiff STModel 𝓘(ℝ) ∞ B ∧ φ=ᶠ[𝓝 y] B ∘ π := by
    by_cases Y : y∈V
    · exact ⟨b,bS,(Vo.eventually_mem Y).mono (fun z Z=>by simp [φ,Z])⟩
    · refine ⟨fun _=>0,contMDiff_const,?_⟩
      filter_upwards [Qc.isOpen_compl.eventually_mem (fun h=>Y (QV h))] with z Z
      have z0 : φ z=0 := notMem_support.mp (fun h=>Z (supQ h))
      exact z0
  have φc : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨B,BS,J⟩ := rep y
    exact (BS.continuous.comp πc).continuousAt.congr J.symm
  have near : ∀ᶠ y in 𝓝 a,φ y=1 := by
    have BN : ∀ᶠ m in 𝓝 (π a),b m=1 := by simpa using bA
    have B' := πc.continuousAt (x:=a) BN
    filter_upwards [Vo.eventually_mem (QV (interior_subset A)),B'] with y Y F
    simpa [φ,Y] using F
  refine ⟨φ,φc,TS,near,?_,rep⟩
  intro y
  by_cases Y : y∈V
  · simpa [φ,Y] using bI (π y)
  · simp [φ,Y]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_branch_supported_smooth_native_bump