import TOD6_OTHER_END_ACTUAL_TWO_SCREEN_TRIALS_VISIT_PATCH_R3
import TOD6_OTHER_END_ACTUAL_SCREEN_STEP_RETAINS_BOTH_TRIALS_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside}
  {a q b : actualPathClassCover o} {L : H.NormalLeg o a q} {R : H.NormalLeg o q b}

/-- An actual open spacelike sweep around the shared point, written
in both normal stations. The kept neighborhoods and one height
encode just the original patch, for both incident true links. -/
structure OtherEndMarkedPatchGeometry
    (L : H.NormalLeg o a q) (R : H.NormalLeg o q b) (P : Set (actualPathClassCover o)) where
  O : Set SpaceTimeModel
  U : Set SpaceTimeModel
  oOpen : IsOpen O
  uOpen : IsOpen U
  height : actualPathClassCover o → ℝ
  heightCont : Continuous height
  l : ℝ
  r : ℝ
  lPos : 0 < l
  lLt : l < 1
  rPos : 0 < r
  rLt : r < 1
  inL : ∀ t ∈ Icc l 1, L.path t ∈ O ∩ L.D.O
  inR : ∀ t ∈ Icc 0 r, R.path t ∈ U ∩ R.D.O
  negL : height (L.D.lift (L.path l)) < 0
  posR : 0 < height (R.D.lift (R.path r))
  zeroL : ∀ z ∈ O, height (L.D.lift z) = 0 → L.D.lift z ∈ P
  zeroR : ∀ z ∈ U, height (R.D.lift z) = 0 → R.D.lift z ∈ P

/-- Transport the true positive screen across two aligned prompt
legs through the marked geometry. The two second-order variations
can fall on different sides of the original patch at the joint. -/
theorem other_end_actual_two_aligned_legs_transport_screen_through_original_patch
    (A P : Set (actualPathClassCover o)) (D : OtherEndMarkedPatchGeometry L R P)
    (hLN : L.world = 0) (hRN : R.world = 0)
    (s : ℝ) (hs : 0 < s) (hS : R.k0 = s • L.k1)
    (hA : otherEndScreenArrival (H:=H) A a L.k0) :
    otherEndScreenArrivalThrough (H:=H) A P b R.k1 := by
  obtain ⟨X,Y,W,Z,c,d,hXY,hc,hd,hI₁,hI₂,hp⟩ := hA
  obtain ⟨X',Y',u,v,W',Z',c',d',hLu,hLv,hXY',hc',hd',hLuI,hLvI,hp'⟩ :=
    other_end_actual_screen_step_retains_both_trials_with_same_positive_budget L hLN W Z hXY hp
  have hRXY : LightScreen (H.g (H.coverPoint o q)) R.k0 X' Y' := hS.symm ▸ hXY'.rescale s
  have hRp : 0 < H.g (H.coverPoint o q) R.k0 W' + H.g (H.coverPoint o q) R.k0 Z' := by
    let B : ChartBilinear := H.g (H.coverPoint o q)
    change 0 < B R.k0 W' + B R.k0 Z'
    let k : SpaceTimeModel := L.k1
    have hSk : R.k0 = s • k := hS
    rw [hSk]
    change 0 < B (s • k) W' + B (s • k) Z'
    rw [map_smul,smul_apply,smul_apply,← smul_add,smul_eq_mul]
    exact mul_pos hs hp'
  obtain ⟨X'',Y'',u',v',W'',Z'',c'',d'',hRu,hRv,hXY'',hc'',hd'',hRuI,hRvI,hp''⟩ :=
    other_end_actual_screen_step_retains_both_trials_with_same_positive_budget R hRN W' Z' hRXY hRp
  refine ⟨X'',Y'',W'',Z'',c'',d'',hXY'',hc'',hd'',?_,?_,hp''⟩
  · exact other_end_two_actual_screen_trials_retain_marked_crossing A P L R hLN hRN hLu hRu hc hc' hc'' hLuI hRuI hI₁ D.O D.U D.oOpen D.uOpen
      D.height D.heightCont D.l D.r D.lPos D.lLt D.rPos D.rLt D.inL D.inR D.negL D.posR D.zeroL D.zeroR
  · exact other_end_two_actual_screen_trials_retain_marked_crossing A P L R hLN hRN hLv hRv hd hd' hd'' hLvI hRvI hI₂ D.O D.U D.oOpen D.uOpen
      D.height D.heightCont D.l D.r D.lPos D.lLt D.rPos D.rLt D.inL D.inR D.negL D.posR D.zeroL D.zeroR

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_two_aligned_legs_transport_screen_through_original_patch