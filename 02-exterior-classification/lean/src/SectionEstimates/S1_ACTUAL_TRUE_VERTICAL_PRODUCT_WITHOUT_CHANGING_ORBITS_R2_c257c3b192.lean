import TOD4_TOD5_S1_ACTUAL_TRUE_TEMPORAL_VERTICAL_FLOW_AND_ONE_TRANSVERSE_PHYSICAL_SCREEN_SUPPLY_AN_ACTUAL_PRODUCT_CHART

open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- A true short vertical box can read its temporal scalar
literally as the height coordinate. Only the additive screen
clock is removed, leaving every actual original vertical curve
and every transverse label fixed. -/
theorem actualS1_same_native_vertical_product_reparametrizes_by_its_exact_temporal_height
    (E : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel)
    (Φ : SpaceTimeModel×ℝ→SpaceTimeModel) (f : SpaceModel→SpaceTimeModel)
    (τ : SpaceTimeModel→ℝ) (V : Set SpaceModel) (Vo : IsOpen V) (z : SpaceModel) (Z : z∈V)
    (C : ContinuousOn (τ∘f) V) (pE : (0,z)∈E.source)
    (read : ∀ p∈E.source,E p=Φ (f p.2,p.1)∧τ (E p)=τ (f p.2)+p.1) :
    ∃ F : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel,
      (τ (f z),z)∈F.source ∧
      (∀ p∈F.source,p.2∈V∧τ (F p)=p.1∧F p=Φ (f p.2,p.1-τ (f p.2))) := by
  let q : SpaceModel→ℝ := τ∘f
  let S : Set (ℝ×SpaceModel) := Prod.snd ⁻¹' V
  let a (p : ℝ×SpaceModel) := (p.1-q p.2,p.2)
  let b (p : ℝ×SpaceModel) := (p.1+q p.2,p.2)
  have So : IsOpen S := Vo.preimage continuous_snd
  have qC : ContinuousOn (q∘(Prod.snd : ℝ×SpaceModel→SpaceModel)) S :=
    C.comp continuous_snd.continuousOn (fun _ X=>X)
  have aC : ContinuousOn a S := (continuous_fst.continuousOn.sub qC).prodMk continuous_snd.continuousOn
  have bC : ContinuousOn b S := (continuous_fst.continuousOn.add qC).prodMk continuous_snd.continuousOn
  let W : OpenPartialHomeomorph (ℝ×SpaceModel) (ℝ×SpaceModel) :=
    { toFun := a
      invFun := b
      source := S
      target := S
      map_source' := fun _ W=>W
      map_target' := fun _ W=>W
      left_inv' := fun p _=>Prod.ext (sub_add_cancel _ _) rfl
      right_inv' := fun p _=>Prod.ext (add_sub_cancel_right _ _) rfl
      open_source := So
      open_target := So
      continuousOn_toFun := aC
      continuousOn_invFun := bC }
  let F := W.trans E
  have zW : (τ (f z),z)∈W.source := Z
  have z₀ : W (τ (f z),z)=(0,z) := Prod.ext (sub_self _) rfl
  refine ⟨F,⟨zW,by change W (τ (f z),z)∈E.source; rw [z₀]; exact pE⟩,fun p P=>?_⟩
  have A : p.2∈V := P.1
  have B : W p∈E.source := P.2
  obtain ⟨r,c⟩ := read (W p) B
  change F p=Φ (f p.2,p.1-τ (f p.2)) at r
  change τ (F p)=τ (f p.2)+(p.1-τ (f p.2)) at c
  exact ⟨A,c.trans (by ring),r⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_native_vertical_product_reparametrizes_by_its_exact_temporal_height
