import TOD4_TOD5_S1_ACTUAL_FINITE_SEPARATED_LABEL_WEIGHTS_HAVE_SMOOTH_NATIVE_GERMS_R3
import TOD4_S1_ACTUAL_INWARD_FINITE_CUTOFF_PRESERVES_PHYSICAL_FACES_R5

open Set Filter Function Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
variable {M L : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace L]

/-- The original finite label partition glues a single field.
Smoothness is proved as an actual ambient germ at each selected
label: outside a particular closed support no arbitrary
transition or extension of that field is used. Positive incident
conormals retain their strict sign under the same mixture. -/
theorem actualS1_same_finite_separated_ambient_germs_glue_smooth_true_inward_field
    {I : Type*} (J : Finset I) (π : L→M) (O : Set L) (Q : I→Set L)
    (Qc : ∀ i,IsClosed (Q i)) (w : I→L→ℝ) (v : I→L→SpaceTimeModel)
    (wQ : ∀ i∈J,tsupport (w i)⊆Q i)
    (wRep : ∀ i∈J,∀ x∈O,∃ b : M→ℝ,ContMDiffAt STModel 𝓘(ℝ) ∞ b (π x) ∧ w i=ᶠ[𝓝 x] b∘π)
    (vRep : ∀ i∈J,∀ x∈O,x∈Q i→
      ∃ A : M→SpaceTimeModel,ContMDiffAt STModel 𝓘(ℝ,SpaceTimeModel) ∞ A (π x) ∧ v i=ᶠ[𝓝 x] A∘π)
    (nonneg : ∀ x∈O,∀ i∈J,0≤w i x) (mass : ∀ x∈O,∑ i∈J,w i x=1) :
    let F := fun x=>∑ i∈J,w i x • v i x
    (∀ x∈O,∃ A : M→SpaceTimeModel,ContMDiffAt STModel 𝓘(ℝ,SpaceTimeModel) ∞ A (π x) ∧ F=ᶠ[𝓝 x] A∘π) ∧
    ∀ x∈O,∀ ℓ : SpaceTimeModel→L[ℝ]ℝ,(∀ i∈J,0<w i x→0<ℓ (v i x))→0<ℓ (F x) := by
  classical
  intro F
  have term (x : L) (X : x∈O) (i : I) (I : i∈J) :
      ∃ A : M→SpaceTimeModel,ContMDiffAt STModel 𝓘(ℝ,SpaceTimeModel) ∞ A (π x) ∧
        (fun y=>w i y • v i y)=ᶠ[𝓝 x] A∘π := by
    by_cases Qx : x∈Q i
    · obtain ⟨b,bS,B⟩ := wRep i I x X
      obtain ⟨C,cS,E⟩ := vRep i I x X Qx
      refine ⟨fun p=>b p • C p,bS.smul cS,?_⟩
      filter_upwards [B,E] with y W V
      exact congrArg₂ (· • ·) W V
    · refine ⟨fun _=>0,contMDiffAt_const,?_⟩
      filter_upwards [(Qc i).isOpen_compl.eventually_mem Qx] with y Y
      have Z : w i y=0 := notMem_support.mp (fun s=>Y (wQ i I (subset_tsupport _ s)))
      rw [Z,zero_smul]
      rfl
  refine ⟨?_,?_⟩
  · intro x X
    have aux (A : Finset I) (AJ : A⊆J) :
        ∃ G : M→SpaceTimeModel,ContMDiffAt STModel 𝓘(ℝ,SpaceTimeModel) ∞ G (π x) ∧
          (fun y=>∑ i∈A,w i y • v i y)=ᶠ[𝓝 x] G∘π := by
      induction A using Finset.induction_on with
      | empty =>
        exact ⟨fun _=>0,contMDiffAt_const,Eventually.of_forall (fun _=>by simp)⟩
      | @insert i B iB IH =>
        have iJ := AJ (Finset.mem_insert_self i B)
        have BJ : B⊆J := fun j J=>AJ (Finset.mem_insert_of_mem J)
        obtain ⟨a,as,AE⟩ := term x X i iJ
        obtain ⟨b,bs,BE⟩ := IH BJ
        refine ⟨fun y=>a y+b y,as.add bs,?_⟩
        filter_upwards [AE,BE] with y A B
        simp only [Finset.sum_insert iB]
        exact congrArg₂ (·+·) A B
    exact aux J (by intro i I;exact I)
  · intro x X ℓ H
    exact actualS1_physical_finite_inward_mixture J (fun i=>w i x) (fun i=>v i x) ℓ
      (nonneg x X) (mass x X) H

end
end EMClassification
#print axioms EMClassification.actualS1_same_finite_separated_ambient_germs_glue_smooth_true_inward_field
