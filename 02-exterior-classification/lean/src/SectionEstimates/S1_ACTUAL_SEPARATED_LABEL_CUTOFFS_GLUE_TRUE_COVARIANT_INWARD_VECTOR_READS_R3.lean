import TOD4_S1_ACTUAL_CUTOFF_OF_ONE_TRUE_PHYSICAL_CONSTANT_OBSERVER_R2
import TOD4_TOD5_S1_ACTUAL_FINITE_LABEL_PARTITION_GLUES_ONE_NATIVE_INWARD_FIELD_GERM_R2

open Set Filter Function Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
variable {M S L : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [TopologicalSpace L]

set_option maxHeartbeats 2400000 in
/-- A native written constant in any source box is first pulled
back as an actual tangent vector, then mixed along the retained
label. Across all boxes the same field is strictly inward;
smoothness uses the actual transition derivative rather than
identifying the two charts' written vector slots. -/
theorem ClassificationInput.actualS1_same_label_cutoffs_glue_covariant_original_inward_reads
    (H : ClassificationInput (M:=M) (S:=S)) {I : Type*}
    (J : Finset I) (π : L→M) (πC : Continuous π) (O : Set L) (Q : I→Set L)
    (Qc : ∀ i,IsClosed (Q i)) (w : I→L→ℝ) (p : I→M) (v : I→SpaceTimeModel)
    (wQ : ∀ i∈J,tsupport (w i)⊆Q i)
    (W : ∀ i∈J,∀ x∈O,∃ b : M→ℝ,
      ContMDiffAt STModel 𝓘(ℝ) ∞ b (π x) ∧ w i=ᶠ[𝓝 x] b∘π)
    (room : ∀ i∈J,∀ x∈O,x∈Q i→π x∈(extChartAt STModel (p i)).source)
    (nonneg : ∀ x∈O,∀ i∈J,0≤w i x) (mass : ∀ x∈O,∑ i∈J,w i x=1) :
    let V := fun x : L=> (∑ i∈J,w i x • chartBackward (p i) (π x) (v i) : TVec (π x))
    (∀ (x : L),x∈O→∀ q : M,π x∈(extChartAt STModel q).source→
      let e := extChartAt STModel q
      ∃ A : SpaceTimeModel→SpaceTimeModel,ContDiffAt ℝ ∞ A (e (π x)) ∧
        (fun y=>chartForward q (π y) (V y))=ᶠ[𝓝 x] A∘e∘π) ∧
    ∀ x∈O,∀ (q : M) (ℓ : SpaceTimeModel→L[ℝ]ℝ),
      (∀ i∈J,0<w i x→0<ℓ (chartForward q (π x) (chartBackward (p i) (π x) (v i))))→
      0<ℓ (chartForward q (π x) (V x)) := by
  classical
  intro V
  constructor
  · intro x X q Y e
    have term (i : I) (K : i∈J) :
        ∃ A : SpaceTimeModel→SpaceTimeModel,ContDiffAt ℝ ∞ A (e (π x)) ∧
        (fun y=>chartForward q (π y) (w i y • chartBackward (p i) (π y) (v i)))=ᶠ[𝓝 x] A∘e∘π := by
      by_cases Hx : x∈Q i
      · set m := p i
        let e' := extChartAt STModel m
        let r := H.rechart m q
        let s := H.rechart q m
        have Y' : π x∈e'.source := room i K x X Hx
        obtain ⟨b,bS,bE⟩ := W i K x X
        have E : s (e (π x))=e' (π x) := H.rechart_val Y m
        have Yr : e'.symm (e' (π x))∈e.source := by rw [e'.left_inv Y']; exact Y
        have Ys : e.symm (e (π x))∈e'.source := by rw [e.left_inv Y]; exact Y'
        have sS := H.actual_rechart_smooth_on_original_overlap q m (e.map_source Y) Ys
        have rS := H.actual_rechart_smooth_on_original_overlap m q (e'.map_source Y') Yr
        have rD : ContDiffAt ℝ ∞ (fun z=>fderiv ℝ r z (v i)) (s (e (π x))) := by
          rw [E]
          exact (rS.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
        have B0 : e.symm (e (π x))=π x := e.left_inv Y
        have B1 : ContMDiffAt 𝓘(ℝ,SpaceTimeModel) STModel ∞ e.symm (e (π x)) :=
          (contMDiffOn_extChartAt_symm q).contMDiffAt
          ((isOpen_extChartAt_target q).mem_nhds (e.map_source Y))
        have B2 : ContMDiffAt 𝓘(ℝ,SpaceTimeModel) 𝓘(ℝ) ∞ (b∘e.symm) (e (π x)) :=
          (show ContMDiffAt STModel 𝓘(ℝ) ∞ b (e.symm (e (π x))) from B0.symm ▸ bS).comp _ B1
        refine ⟨fun z=>b (e.symm z) • fderiv ℝ r (s z) (v i),
          (contMDiffAt_iff_contDiffAt.mp B2).smul (rD.comp _ sS),?_⟩
        filter_upwards [bE,πC.continuousAt.tendsto.eventually ((isOpen_extChartAt_source q).eventually_mem Y),
          πC.continuousAt.tendsto.eventually ((isOpen_extChartAt_source m).eventually_mem Y')] with y W Y Y'
        have D := H.rechart_deriv Y' Y (chartBackward m (π y) (v i))
        change fderiv ℝ r (e' (π y)) (chartForward m (π y) (chartBackward m (π y) (v i)))=_ at D
        rw [chartForward_backward _ _ Y',←H.rechart_val Y m] at D
        change chartForward q (π y) (w i y • chartBackward m (π y) (v i)) =
          b (e.symm (e (π y))) • fderiv ℝ r (s (e (π y))) (v i)
        rw [map_smul,D,e.left_inv Y]
        exact congrArg (fun a : ℝ=>a • chartForward q (π y) (chartBackward m (π y) (v i))) W
      · refine ⟨fun _=>0,contDiffAt_const,?_⟩
        filter_upwards [(Qc i).isOpen_compl.eventually_mem Hx] with y Y
        have Z : w i y=0 := notMem_support.mp (fun S=>Y (wQ i K (subset_tsupport _ S)))
        change chartForward q (π y) (w i y • chartBackward (p i) (π y) (v i))=0
        rw [Z,zero_smul,map_zero]
    have finite (A : Finset I) (AJ : A⊆J) :
        ∃ R : SpaceTimeModel→SpaceTimeModel,ContDiffAt ℝ ∞ R (e (π x)) ∧
        (fun y=>∑ i∈A,chartForward q (π y) (w i y • chartBackward (p i) (π y) (v i)))=ᶠ[𝓝 x]
          R∘e∘π := by
      induction A using Finset.induction_on with
      | empty => exact ⟨fun _=>0,contDiffAt_const,Eventually.of_forall (fun _=>by simp)⟩
      | @insert i B iB IH =>
        obtain ⟨a,aS,AE⟩ := term i (AJ (Finset.mem_insert_self _ _))
        obtain ⟨b,bS,BE⟩ := IH (fun j J'=>AJ (Finset.mem_insert_of_mem J'))
        refine ⟨fun z=>a z+b z,aS.add bS,?_⟩
        filter_upwards [AE,BE] with y A B
        simp only [Finset.sum_insert iB]
        exact congrArg₂ (·+·) A B
    obtain ⟨F,FS,FE⟩ := finite J Subset.rfl
    refine ⟨F,FS,FE.mono (fun y H=>?_ )⟩
    change chartForward q (π y) (∑ i∈J,w i y • chartBackward (p i) (π y) (v i))=_
    rw [map_sum]
    exact H
  · intro x X q ℓ C
    change 0<ℓ (chartForward q (π x) (∑ i∈J,w i x • chartBackward (p i) (π x) (v i)))
    rw [map_sum]
    simp_rw [map_smul]
    exact actualS1_physical_finite_inward_mixture J (fun i=>w i x)
      (fun i=>chartForward q (π x) (chartBackward (p i) (π x) (v i))) ℓ
      (nonneg x X) (mass x X) C

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_label_cutoffs_glue_covariant_original_inward_reads
