import C30RSeatEndsTrueBoost
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- The original section atlas and the stationary normal bundle use exactly the same
physical registrations at every marked double, even if some projected events coincide. -/
def TrueMeasuredBoostSystem (H:ClassificationInput (M:=M) (S:=S))
    (A:(y:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark y.val):Prop:=
    let X:=H.originalPhysicalSeparatedDoubleSurface
    ∀f:X→ℝ,(∀y,0<f y)→
    let P:=H.originalDoubleKillingLabel;let q:=fun y:X=>y.val.point
    let k:=fun y:X=>(A y).gaugedOutgoing (f y);let n:=fun y:X=>(A y).gaugedIncoming (f y)
    let phase:=originalCornerNormalPhase q k n
    let a:=fun (s:ℝ)(y:X)=>2*H.g (q (P s y)) (H.framePush s (q y) (k y)) (n (P s y))
    (∀y,∃O:Set (ℝ×ℝ),IsOpen O ∧ (0:ℝ×ℝ)∈O ∧
      ∀v∈O,∃w,H.Flight 1 (phase y v.1 v.2) w) ∧
    (∀s y,0<a s y ∧ H.framePush s (q y) (k y)=a s y • k (P s y) ∧
      H.framePush s (q y) (n y)=(a s y)⁻¹ • n (P s y)) ∧
    (∀y,a 0 y=1) ∧ (∀t s y,a (t+s) y=a s y*a t (P s y)) ∧
    (∀s y x z,H.stationaryPhase s (phase y x z)=phase (P s y) (a s y*x) ((a s y)⁻¹*z)) ∧
    (∀s y x z w,H.Flight 1 (phase y x z) w→
      H.Flight 1 (phase (P s y) (a s y*x) ((a s y)⁻¹*z)) (H.stationaryPhase s w) ∧
      H.actualExpBase (phase (P s y) (a s y*x) ((a s y)⁻¹*z))=H.flow.eval s (H.actualExpBase (phase y x z))) ∧
    (∀s y x z,x≠0→z≠0→
      normalLogTime (a s y*x) ((a s y)⁻¹*z)=normalLogTime x z+Real.log (a s y) ∧
      normalLogRadius (a s y*x) ((a s y)⁻¹*z)=normalLogRadius x z) ∧
    ∀(w:X→ℝ)(s:ℝ)(y:X),
      2*H.g (q (P s y)) (H.framePush s (q y) (Real.exp (w y) • k y)) (Real.exp (-w (P s y)) • n (P s y))=
       Real.exp (w y-w (P s y))*a s y

theorem every_chosen_physical_registration_has_its_true_all_time_normal_system
    (H:ClassificationInput (M:=M) (S:=S))
    (A:(y:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark y.val):
    TrueMeasuredBoostSystem H A := by
  let X:=H.originalPhysicalSeparatedDoubleSurface
  intro f fp P q k n phase a
  obtain ⟨moving,zero,add,cob⟩:=H.every_actual_separated_double_label_carries_the_same_original_positive_normal_boost_cocycle_measured_from_its_genuinely_translated_frames_and_the_exact_gauge_coboundary_at_all_real_times A f fp
  have move(s:ℝ)(y:X)(x z:ℝ):H.stationaryPhase s (phase y x z)=phase (P s y) (a s y*x) ((a s y)⁻¹*z):=by
    apply Prod.ext
    · rfl
    · let D:=H.framePush s (q y)
      change D (x • k y+z • n y)=(a s y*x) • k (P s y)+((a s y)⁻¹*z) • n (P s y)
      rw [map_add,map_smul,map_smul,show D (k y)=a s y • k (P s y) from (moving s y).2.1,
        show D (n y)=(a s y)⁻¹ • n (P s y) from (moving s y).2.2,smul_smul,smul_smul,mul_comm x,mul_comm z]
  refine ⟨?_,moving,zero,add,move,?_,?_,cob⟩
  · intro y
    let L:=fun _:Unit=>y
    let K:=fun _:Unit=>k y
    let N:=fun _:Unit=>n y
    obtain ⟨U,uo,u0,pay⟩:=H.any_true_stationary_translation_of_an_actual_separated_corner_carries_the_whole_original_two_normal_exponential_patch_to_the_independently_chosen_receiving_corner_even_when_the_label_and_scale_change L K N () continuousAt_const L K N continuousAt_const continuousAt_const
    let pick:=fun v:ℝ×ℝ=>(v,())
    refine ⟨pick ⁻¹' U,uo.preimage (continuous_id.prodMk continuous_const),u0,?_⟩
    intro v hv
    exact (pay (pick v) hv).1
  · intro s y x z w fly
    have trans:=H.stationaryPhase_flight s fly
    change H.Flight 1 (H.stationaryPhase s (phase y x z)) (H.stationaryPhase s w) at trans
    rw [move] at trans
    refine ⟨trans,?_⟩
    unfold ClassificationInput.actualExpBase
    rw [H.actualExpPhase_eq_of_true_flight fly,H.actualExpPhase_eq_of_true_flight trans]
    rfl
  · intro s y x z hx hz
    have h:(a s y)≠0:=(moving s y).1.ne'
    simp only [normalLogTime,normalLogRadius,Real.log_mul h hx,Real.log_mul (inv_ne_zero h) hz,Real.log_inv]
    constructor <;> ring

private theorem preserving_the_marks_at_an_injective_label_space
    {X Y:Type*}(j:X→Y)(inj:Injective j)(F:Y→Type*)(inh:∀y,Nonempty (F y))
    (chosen:∀x,F (j x)):∃B:∀y,F y,∀x,B (j x)=chosen x:=by
  classical
  have selectone(y:Y):∃v:F y,∀x (h:j x=y),h ▸ chosen x=v:=by
    by_cases hit:∃x,j x=y
    · obtain ⟨x,rfl⟩:=hit
      refine ⟨chosen x,?_⟩
      intro x' h
      have eq:x'=x:=inj h
      subst x'
      rfl
    · exact ⟨Classical.choice (inh y),fun x h=>(hit ⟨x,h⟩).elim⟩
  choose B rec using selectone
  exact ⟨B,fun x=>(rec (j x) x rfl).symm⟩

/-- One finite covering of all actual double labels of S₁, with the global
original stationary exponential transport measured in those very markings. -/
theorem the_same_original_finite_Rindler_atlas_reads_the_global_stationary_action_by_its_own_physical_boosts
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H):
    ∃ (D:∀ l:doubleEdgeOf R,OneOriginalMaterialDoubleRoom R l)(t:Finset (doubleEdgeOf R))
      (A:(y:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark y.val),
      (∀l:doubleEdgeOf R,∃i∈t,originalDoubleInclusion R l∈(D i).target) ∧
      (∀l:doubleEdgeOf R,A (originalDoubleInclusion R l)=(D l).mark) ∧ TrueMeasuredBoostSystem H A :=by
  classical
  obtain ⟨D,t,cover⟩:=all_original_double_labels_of_the_same_section_admit_a_finite_material_stationary_Rindler_cover R
  have injective:Injective (originalDoubleInclusion R):=by
    intro i j h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun v:H.originalPhysicalSeparatedDoubleSurface=>v.val) h
  have supply(y:H.originalPhysicalSeparatedDoubleSurface):Nonempty (H.ActualDoubleAxisMark y.val):=by
    obtain ⟨A,_⟩:=H.the_registered_original_double_axis_mark_and_the_open_separated_side_window_can_always_be_chosen_to_use_the_identical_original_physical_room_and_DOC_representative y.val y.property.1 y.property.2
    exact ⟨A⟩
  obtain ⟨A,same⟩:=preserving_the_marks_at_an_injective_label_space (originalDoubleInclusion R) injective (fun y=>H.ActualDoubleAxisMark y.val) supply (fun i=>(D i).mark)
  exact ⟨D,t,A,cover,same,every_chosen_physical_registration_has_its_true_all_time_normal_system H A⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_finite_Rindler_atlas_reads_the_global_stationary_action_by_its_own_physical_boosts
