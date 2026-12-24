import TOD4_TOD5_S1_ACTUAL_SEPARATED_LABEL_CUTOFFS_GLUE_TRUE_COVARIANT_INWARD_VECTOR_READS_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
variable {M S L : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace L]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 2900000 in
/-- The native vector read exists on one genuine open smooth room
of each original label, not just order by order at its center.
The charts and support positivity are those of the same covariant
finite partition. -/
theorem ClassificationInput.actualS1_same_inward_finite_partition_has_actual_open_smooth_vector_representatives
    (H : ClassificationInput (M:=M) (S:=S)) {I : Type*}
    (J : Finset I) (π : L→M) (πC : Continuous π) (O : Set L) (Q : I→Set L)
    (Qc : ∀ i,IsClosed (Q i)) (w : I→L→ℝ) (p : I→M) (v : I→SpaceTimeModel)
    (wQ : ∀ i∈J,tsupport (w i)⊆Q i)
    (W : ∀ i∈J,∀ x∈O,∃ (b : M→ℝ) (U : Set M),IsOpen U∧π x∈U ∧
      ContMDiffOn STModel 𝓘(ℝ) ∞ b U ∧ w i=ᶠ[𝓝 x] b∘π)
    (room : ∀ i∈J,∀ x∈O,x∈Q i→π x∈(extChartAt STModel (p i)).source) :
    let V := fun x : L=> (∑ i∈J,w i x • chartBackward (p i) (π x) (v i) : TVec (π x))
    ∀ (x : L),x∈O→∀ q : M,π x∈(extChartAt STModel q).source→
      let e := extChartAt STModel q
      ∃ (A : SpaceTimeModel→SpaceTimeModel) (U : Set SpaceTimeModel),IsOpen U ∧ e (π x)∈U ∧
        ContDiffOn ℝ ∞ A U ∧ (fun y=>chartForward q (π y) (V y))=ᶠ[𝓝 x] A∘e∘π := by
  classical
  intro V x X q Y e
  have term (i : I) (I : i∈J) :
      ∃ (A : SpaceTimeModel→SpaceTimeModel) (U : Set SpaceTimeModel),IsOpen U∧e (π x)∈U ∧
        ContDiffOn ℝ ∞ A U ∧
        (fun y=>chartForward q (π y) (w i y • chartBackward (p i) (π y) (v i)))=ᶠ[𝓝 x] A∘e∘π := by
    by_cases Hx : x∈Q i
    · let m := p i
      let e' := extChartAt STModel m
      let r := H.rechart m q
      let s := H.rechart q m
      have Y' : π x∈e'.source := room i I x X Hx
      obtain ⟨b,B,Bo,Bx,bS,bE⟩ := W i I x X
      let U := e.target∩e.symm ⁻¹' (e'.source∩B)
      let T := e'.target∩e'.symm ⁻¹' e.source
      have Uo : IsOpen U := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
        (isOpen_extChartAt_target q) ((isOpen_extChartAt_source m).inter Bo)
      have To : IsOpen T := (continuousOn_extChartAt_symm m).isOpen_inter_preimage
        (isOpen_extChartAt_target m) (isOpen_extChartAt_source q)
      have Ux : e (π x)∈U := by
        refine ⟨e.map_source Y,?_⟩
        change e.symm (e (π x))∈e'.source∩B
        rw [e.left_inv Y]
        exact ⟨Y',Bx⟩
      have sr : ContDiffOn ℝ ∞ s U := fun z Z=>
        (H.actual_rechart_smooth_on_original_overlap q m Z.1 Z.2.1).contDiffWithinAt
      have rr : ContDiffOn ℝ ∞ r T := fun z Z=>
        (H.actual_rechart_smooth_on_original_overlap m q Z.1 Z.2).contDiffWithinAt
      have sT : MapsTo s U T := by
        intro z Z
        have E := H.rechart_val (e.map_target Z.1) m
        change s (e (e.symm z))=e' (e.symm z) at E
        rw [e.right_inv Z.1] at E
        rw [E]
        refine ⟨e'.map_source Z.2.1,?_⟩
        change e'.symm (e' (e.symm z))∈e.source
        rw [e'.left_inv Z.2.1]
        exact e.map_target Z.1
      have rd : ContDiffOn ℝ ∞ (fun z=>fderiv ℝ r z (v i)) T :=
        (rr.fderiv_of_isOpen To (m:=∞) (by simp)).clm_apply contDiffOn_const
      have bs : ContMDiffOn 𝓘(ℝ,SpaceTimeModel) 𝓘(ℝ) ∞ (b∘e.symm) U :=
        bS.comp ((contMDiffOn_extChartAt_symm q).mono inter_subset_left) (fun _ Z=>Z.2.2)
      refine ⟨fun z=>b (e.symm z) • fderiv ℝ r (s z) (v i),U,Uo,Ux,
        (contMDiffOn_iff_contDiffOn.mp bs).smul (rd.comp sr sT),?_⟩
      filter_upwards [bE,πC.continuousAt.tendsto.eventually ((isOpen_extChartAt_source q).eventually_mem Y),
        πC.continuousAt.tendsto.eventually ((isOpen_extChartAt_source m).eventually_mem Y')] with y W Y Y'
      have D := H.rechart_deriv Y' Y (chartBackward m (π y) (v i))
      change fderiv ℝ r (e' (π y)) (chartForward m (π y) (chartBackward m (π y) (v i)))=_ at D
      rw [chartForward_backward _ _ Y',←H.rechart_val Y m] at D
      change chartForward q (π y) (w i y • chartBackward m (π y) (v i)) =
        b (e.symm (e (π y))) • fderiv ℝ r (s (e (π y))) (v i)
      rw [map_smul,D,e.left_inv Y]
      exact congrArg (fun a : ℝ=>a • chartForward q (π y) (chartBackward m (π y) (v i))) W
    · refine ⟨fun _=>0,univ,isOpen_univ,mem_univ _,contDiffOn_const,?_⟩
      filter_upwards [(Qc i).isOpen_compl.eventually_mem Hx] with y Y
      have Z : w i y=0 := notMem_support.mp (fun S=>Y (wQ i I (subset_tsupport _ S)))
      change chartForward q (π y) (w i y • chartBackward (p i) (π y) (v i))=0
      rw [Z,zero_smul,map_zero]
  have finite (A : Finset I) (AJ : A⊆J) :
      ∃ (R : SpaceTimeModel→SpaceTimeModel) (U : Set SpaceTimeModel),IsOpen U∧e (π x)∈U ∧
        ContDiffOn ℝ ∞ R U ∧
        (fun y=>∑ i∈A,chartForward q (π y) (w i y • chartBackward (p i) (π y) (v i)))=ᶠ[𝓝 x] R∘e∘π := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _=>0,univ,isOpen_univ,mem_univ _,contDiffOn_const,Eventually.of_forall (fun _=>by simp)⟩
    | @insert i B iB IH =>
      obtain ⟨a,U,Uo,UX,aS,AE⟩ := term i (AJ (Finset.mem_insert_self _ _))
      obtain ⟨b,T,To,TX,bS,BE⟩ := IH (fun j J'=>AJ (Finset.mem_insert_of_mem J'))
      refine ⟨fun z=>a z+b z,U∩T,Uo.inter To,⟨UX,TX⟩,
        (aS.mono inter_subset_left).add (bS.mono inter_subset_right),?_⟩
      filter_upwards [AE,BE] with y A B
      simp only [Finset.sum_insert iB]
      exact congrArg₂ (·+·) A B
  obtain ⟨F,U,Uo,UX,FS,FE⟩ := finite J Subset.rfl
  refine ⟨F,U,Uo,UX,FS,FE.mono (fun y H=>?_ )⟩
  change chartForward q (π y) (∑ i∈J,w i y • chartBackward (p i) (π y) (v i))=_
  rw [map_sum]
  exact H

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_inward_finite_partition_has_actual_open_smooth_vector_representatives
