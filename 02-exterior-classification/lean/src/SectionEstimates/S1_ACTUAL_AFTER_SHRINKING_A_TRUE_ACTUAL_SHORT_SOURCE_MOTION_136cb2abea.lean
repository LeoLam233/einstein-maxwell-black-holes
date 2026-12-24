import TOD4_TOD5_S1_ACTUAL_THE_FOUR_GENUINE_VISIBLE_FORMS_PAY_ONE_SMALL_BUFFERED_EXACT_TEMPORAL_RECTANGLE_R3

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology
noncomputable section

set_option maxHeartbeats 1900000 in
/-- Continuity of the actual weak height at the original anchor
allows one open transverse shrinking after the true short source
is fixed. Every closed-visible contact in the smaller chart lies
strictly between the artificial time caps and is literally a motion
from its own fixed-clock representative in the same short source. -/
theorem actualS1_true_closed_weak_height_contacts_become_literal_short_source_motions_after_a_single_open_shrinking
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph (ℝ×SpaceModel) X)
    (U : Set X) (φ : ℝ×X→X) (a r : ℝ) (p : SpaceModel)
    (D : Set (SpaceModel×ℝ))
    (R : ActualS1ExactVisibleNativeRectangle D
      {q | (q.2,q.1)∈e.source∧q.2∈Ioo (a-r) (a+r)∧e (q.2,q.1)∈U} p a)
    (W : Set SpaceModel) (Wo : IsOpen W) (pW : p∈W)
    (move : ∀ y∈ball p R.r,∀ t∈Ioo (a-R.ρ) (a+R.ρ),φ (t-a,e (a,y))=e (t,y)) :
    let C : Set SpaceModel := {y | y∈ball p R.r∧R.lo y≤R.hi y}
    ∀ (q : C) (h : C→ℝ),q.val=p→h q=a→Continuous h→
      ∃ Z : Set SpaceModel,IsOpen Z∧p∈Z∧Z⊆W∩ball p R.r∧
        ∀ y : C,y.val∈Z→h y∈Ioo (a-R.ρ) (a+R.ρ) ∧
          (h y,y.val)∈e.source∧h y-a∈Ioo (-r) r∧e (h y,y.val)∈U ∧
          φ (h y-a,e (a,y.val))=e (h y,y.val) := by
  intro C q h qp hq hC
  let J := Ioo (a-R.ρ) (a+R.ρ)
  have Ja : a∈J := ⟨by linarith only [R.ρ_pos],by linarith only [R.ρ_pos]⟩
  have near : {y : C | h y∈J}∈𝓝 q := by
    have M : J∈𝓝 (h q) := by rw [hq]; exact isOpen_Ioo.mem_nhds Ja
    exact (hC.continuousAt (x:=q)).tendsto M
  rw [nhds_subtype_eq_comap] at near
  obtain ⟨O,On,HP⟩ := mem_comap.mp near
  have On' : O∈𝓝 p := by rwa [←qp]
  obtain ⟨V,VO,Vo,pV⟩ := _root_.mem_nhds_iff.mp On'
  let Z := (V∩W)∩ball p R.r
  refine ⟨Z,(Vo.inter Wo).inter isOpen_ball,⟨⟨pV,pW⟩,mem_ball_self R.r_pos⟩,
    fun _ Z=>⟨Z.1.2,Z.2⟩,?_⟩
  intro y Y
  have hJ : h y∈J := HP (show y.val∈O from VO Y.1.1)
  obtain ⟨src,tR,uR⟩ := R.buffer (show (y.val,h y)∈ball p R.r×ˢJ from ⟨Y.2,hJ⟩)
  exact ⟨hJ,src,⟨by linarith only [tR.1],by linarith only [tR.2]⟩,uR,move y.val Y.2 (h y) hJ⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_closed_weak_height_contacts_become_literal_short_source_motions_after_a_single_open_shrinking
