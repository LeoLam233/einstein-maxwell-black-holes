import TOD4_TOD5_S1_ACTUAL_LOCAL_SMOOTH_INWARD_VECTOR_HAS_ITS_OWN_TRUE_FLOW_BOX

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The actual smooth coordinate field supplies its own
positive-time inward flow through all true incident faces on
any compact piece of one common original launch room. Inward
trajectories are not included as an extra premise. -/
theorem actualS1_same_smooth_inward_field_enters_every_real_incident_face_on_compact_native_patch
    {I : Type*} [Finite I] (F : SpaceTimeModel→SpaceTimeModel) (FS : ContDiff ℝ ∞ F)
    (q : SpaceTimeModel) (O : Set SpaceTimeModel) (Oo : IsOpen O) (qO : q∈O) :
    ∃ U : Set SpaceTimeModel,IsOpen U ∧ q∈U ∧ U⊆O ∧
      ∀ (K : Set SpaceTimeModel),IsCompact K→K⊆U→
      ∀ (d : I→SpaceTimeModel→ℝ),
      (∀ i,ContDiffOn ℝ 1 (d i) O) →
      (∀ i x,x∈K→0≤d i x) →
      (∀ i x,x∈K→d i x=0→0<fderiv ℝ (d i) x (F x)) →
      ∃ (Φ : SpaceTimeModel×ℝ→SpaceTimeModel) (W : Set (SpaceTimeModel×ℝ)) (ε : ℝ),
        0<ε ∧ IsOpen W ∧ ContDiffOn ℝ ∞ Φ W ∧
        (∀ x∈K,(x,0)∈W ∧ Φ (x,0)=x) ∧
        (∀ p∈W,HasDerivAt (fun t=>Φ (p.1,t)) (F (Φ p)) p.2) ∧
        ∀ x∈K,∀ t∈Ioc (0:ℝ) ε,(x,t)∈W ∧ Φ (x,t)∈O ∧ ∀ i,0<d i (Φ (x,t)) := by
  obtain ⟨U0,τ,Φ,W,_,_,_,L,J,Wo,qW,Wsub,WS⟩ :=
    actualS1_smooth_native_inward_direction_field_owns_its_true_local_flow F FS q
  let U := O∩(fun x : SpaceTimeModel=>(x,(0:ℝ))) ⁻¹' W
  have Uo : IsOpen U := Oo.inter (Wo.preimage (continuous_id.prodMk continuous_const))
  have qU : q∈U := ⟨qO,qW⟩
  refine ⟨U,Uo,qU,inter_subset_left,?_⟩
  intro K Kc KU d dS nonneg inward
  have KO : K⊆O := KU.trans inter_subset_left
  have zero (x : SpaceTimeModel) (X : x∈K) : (x,0)∈W ∧ Φ (x,0)=x := by
    have Y : (x,0)∈W := (KU X).2
    exact ⟨Y,L x (Wsub Y).1⟩
  have jet (p : SpaceTimeModel×ℝ) (P : p∈W) :
      HasDerivAt (fun t=>Φ (p.1,t)) (F (Φ p)) p.2 :=
    J p.1 (Wsub P).1 p.2 (Wsub P).2
  obtain ⟨ε,e0,T⟩ := actualS1_compact_physical_inward_flow_enters_all_native_faces K O Kc Oo KO
    d dS nonneg F FS.continuous.continuousOn inward W Wo Φ WS.continuousOn zero jet
  exact ⟨Φ,W,ε,e0,Wo,WS,zero,jet,T⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_smooth_inward_field_enters_every_real_incident_face_on_compact_native_patch
