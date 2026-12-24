import TOD6_ACTUAL_DISTRIBUTION_LINEAR_R4
import TOD6_ACTUAL_DISTRIBUTION_SUPPORT_R2
import NULL_AREA_ACTUAL_COMPACT_PARTITION

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actualNullAreaDistribution_zero (Q : Set M) :
    H.actualNullAreaDistribution Q (0 : M → ℝ) = 0 := by
  unfold actualNullAreaDistribution
  have he : H.actualNullAreaWave (0 : M → ℝ) = 0 := by
    funext x
    change H.actualNullAreaWave (0 : M → ℝ) x = 0
    by_contra hn
    have ht := H.actualNullAreaWave_support (φ:=(0 : M → ℝ)) hn
    simp at ht
  rw [he]
  change (∫ _x in Q, (0:ℝ) ∂H.actualLorentzVolume) = 0
  simp

theorem actualNullAreaDistribution_finset {ι : Type*} (Q : Set M)
    (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i ∈ s, ContMDiff STModel 𝓘(ℝ) ∞ (f i) ∧ HasCompactSupport (f i)) :
    H.actualNullAreaDistribution Q (fun x => ∑ i ∈ s, f i x) =
      ∑ i ∈ s, H.actualNullAreaDistribution Q (f i) := by
  classical
  have hs (s' : Finset ι) (hh : ∀ i ∈ s', ContMDiff STModel 𝓘(ℝ) ∞ (f i) ∧
      HasCompactSupport (f i)) : ContMDiff STModel 𝓘(ℝ) ∞ (fun x => ∑ i ∈ s', f i x) ∧
        HasCompactSupport (fun x => ∑ i ∈ s', f i x) := by
    induction s' using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨contMDiff_const,?_⟩
      change IsCompact (tsupport (0 : M → ℝ))
      simp
    | @insert i s' hi ih =>
      have hA := hh i (Finset.mem_insert_self _ _)
      have hB := ih (fun j hj => hh j (Finset.mem_insert_of_mem hj))
      simp_rw [Finset.sum_insert hi]
      exact ⟨hA.1.add hB.1,hA.2.add hB.2⟩
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact H.actualNullAreaDistribution_zero Q
  | @insert i s hi ih =>
    have hA := hf i (Finset.mem_insert_self _ _)
    have hf' := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hB := hs s hf'
    simp_rw [Finset.sum_insert hi]
    exact (H.actualNullAreaDistribution_add Q hA.1 hB.1 hA.2 hB.2).trans
      (congrArg (fun y => H.actualNullAreaDistribution Q (f i) + y) (ih hf'))

/-- Compact tests are killed when their original support avoids the
relative support of the actual distribution. This needs the finite
smooth partition of the *test*, not a pointwise density on Z. -/
theorem actualNullAreaDistribution_eq_zero_of_offSupport {Q V : Set M}
    {φ : M → ℝ} (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ) (hK : HasCompactSupport φ)
    (hV : tsupport φ ⊆ V) (hOff : Disjoint (tsupport φ) (H.actualNullAreaSupport Q V)) :
    H.actualNullAreaDistribution Q φ = 0 := by
  classical
  have hNear (p : tsupport φ) : ∃ O : Set M, IsOpen O ∧ p.val ∈ O ∧ O ⊆ V ∧
      ∀ f : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ f → HasCompactSupport f →
        tsupport f ⊆ O → H.actualNullAreaDistribution Q f = 0 := by
    have hn : ¬ ∀ O : Set M, IsOpen O → p.val ∈ O → O ⊆ V →
      ∃ f : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧
        tsupport f ⊆ O ∧ H.actualNullAreaDistribution Q f ≠ 0 :=
      fun h => (Set.disjoint_left.mp hOff p.property) ⟨hV p.property,h⟩
    push Not at hn
    exact hn
  choose O hO hp _hOV hZero using hNear
  obtain ⟨w,s,hw,hSum⟩ := H.actualCompact_partition hK O hO hp
  let f := fun i x => w i x * φ x
  have hTs (i : tsupport φ) : tsupport (f i) ⊆ tsupport (w i) :=
    closure_minimal (fun x hx => subset_closure (fun h => hx (show f i x = 0 by simp [f,h])))
      isClosed_closure
  have hf (i : tsupport φ) (hi : i ∈ s) : ContMDiff STModel 𝓘(ℝ) ∞ (f i) ∧
      HasCompactSupport (f i) :=
    ⟨(hw i hi).1.mul hφ,(hw i hi).2.1.of_isClosed_subset isClosed_closure (hTs i)⟩
  have he : (fun x => ∑ i ∈ s, f i x) = φ := by
    funext x
    change (∑ i ∈ s, w i x * φ x) = φ x
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ tsupport φ
    · rw [hSum x hx,one_mul]
    · have h0 : φ x = 0 := by by_contra h; exact hx (subset_closure h)
      rw [h0,mul_zero]
  rw [← he,H.actualNullAreaDistribution_finset Q s f hf]
  exact Finset.sum_eq_zero (fun i hi =>
    hZero i (f i) (hf i hi).1 (hf i hi).2 ((hTs i).trans (hw i hi).2.2.1))

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualNullAreaDistribution_zero
#print axioms EMClassification.ClassificationInput.actualNullAreaDistribution_finset
#print axioms EMClassification.ClassificationInput.actualNullAreaDistribution_eq_zero_of_offSupport
