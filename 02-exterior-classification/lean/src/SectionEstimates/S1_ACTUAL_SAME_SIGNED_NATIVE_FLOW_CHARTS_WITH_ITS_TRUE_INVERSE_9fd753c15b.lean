import TOD4_TOD5_S1_ACTUAL_FIXED_TRUE_INWARD_FLOW_TIME_IS_A_NATIVE_LOCAL_SMOOTH_DIFFEOMORPHISM
import TOD4_TOD5_S1_ACTUAL_TRUE_LOCAL_INWARD_FLOW_ENTERS_EVERY_INCIDENT_FACE_ON_COMPACT_PATCH

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Choose the signed native flow before applying the inward
inequalities. On one uniform positive time slab for a complete
compact patch, it is exactly this flow that lies on the specified
side and whose native negative-time map is a smooth inverse. -/
theorem actualS1_one_signed_native_flow_enters_all_true_faces_and_keeps_its_own_smooth_inverse
    {I : Type*} [Finite I] (F : SpaceTimeModel→SpaceTimeModel) (FS : ContDiff ℝ ∞ F)
    (q : SpaceTimeModel) (O : Set SpaceTimeModel) (Oo : IsOpen O) (qO : q∈O) :
    ∃ U : Set SpaceTimeModel,IsOpen U∧q∈U∧U⊆O∧
      ∀ (K : Set SpaceTimeModel),IsCompact K→K⊆U→
      ∀ d : I→SpaceTimeModel→ℝ,
      (∀ i,ContDiffOn ℝ 1 (d i) O)→
      (∀ i x,x∈K→0≤d i x)→
      (∀ i x,x∈K→d i x=0→0<fderiv ℝ (d i) x (F x))→
      ∃ (Φ : SpaceTimeModel×ℝ→SpaceTimeModel) (W : Set (SpaceTimeModel×ℝ)) (ε : ℝ),
        0<ε∧IsOpen W∧ContDiffOn ℝ ∞ Φ W ∧
        (∀ x∈K,(x,0)∈W∧Φ (x,0)=x)∧
        (∀ p∈W,HasDerivAt (fun t=>Φ (p.1,t)) (F (Φ p)) p.2) ∧
        (∀ x∈K,∀ t∈Ioc (0:ℝ) ε,(x,t)∈W∧Φ (x,t)∈O∧∀ i,0<d i (Φ (x,t))) ∧
        ∀ t∈Icc (-ε) ε,∃ e : OpenPartialHomeomorph SpaceTimeModel SpaceTimeModel,
          K⊆e.source ∧ (∀ x,e x=Φ (x,t)) ∧ (∀ y,e.symm y=Φ (y,-t)) ∧
          ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨Φ,A,η,Ao,qA,η0,S,Z,D,inv,room⟩ :=
    actualS1_true_fixed_time_inward_motion_gives_native_smooth_forward_and_backward_maps F FS q
  let U := A∩O
  let W := A×ˢIoo (-η) η
  have Wo : IsOpen W := Ao.prod isOpen_Ioo
  refine ⟨U,Ao.inter Oo,⟨qA,qO⟩,inter_subset_right,?_⟩
  intro K Kc KU d dS nonneg inward
  have KA : K⊆A := KU.trans inter_subset_left
  have KO : K⊆O := KU.trans inter_subset_right
  have zero (x : SpaceTimeModel) (X : x∈K) : (x,0)∈W∧Φ (x,0)=x :=
    ⟨⟨KA X,neg_lt_zero.mpr η0,η0⟩,Z x (KA X)⟩
  have jet (p : SpaceTimeModel×ℝ) (P : p∈W) :
      HasDerivAt (fun t=>Φ (p.1,t)) (F (Φ p)) p.2 := D p.1 P.1 p.2 P.2
  obtain ⟨a,a0,entry⟩ := actualS1_compact_physical_inward_flow_enters_all_native_faces
    K O Kc Oo KO d dS nonneg F FS.continuous.continuousOn inward W Wo Φ S.continuousOn zero jet
  obtain ⟨b,b0,_,AB⟩ := room K Kc KA
  let ε := min a (min b (η/2))
  have ε0 : 0<ε := lt_min a0 (lt_min b0 (half_pos η0))
  have εa : ε≤a := min_le_left _ _
  have εb : ε≤b := (min_le_right _ _).trans (min_le_left _ _)
  have εη : ε<η := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self η0)
  refine ⟨Φ,W,ε,ε0,Wo,S,zero,jet,fun x X t T=>entry x X t ⟨T.1,T.2.trans εa⟩,?_⟩
  intro t T
  have rt : t∈Ioo (-η) η := ⟨(neg_lt_neg εη).trans_le T.1,T.2.trans_lt εη⟩
  obtain ⟨e,eS,_,fe,ge,E,G⟩ := inv t rt
  refine ⟨e,?_,fe,ge,E,G⟩
  rw [eS]
  intro x X
  exact ⟨KA X,AB x X t ⟨(neg_le_neg εb).trans T.1,T.2.trans εb⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_signed_native_flow_enters_all_true_faces_and_keeps_its_own_smooth_inverse
