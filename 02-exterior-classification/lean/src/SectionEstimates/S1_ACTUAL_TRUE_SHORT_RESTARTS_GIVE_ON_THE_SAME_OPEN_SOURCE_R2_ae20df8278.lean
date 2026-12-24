import TOD4_TOD5_S1_ACTUAL_THE_SIGNED_ORIGINAL_VERTICAL_ON_THE_THICKENING_PAYS_ITS_OWN_RESTART_TRIANGLES_R2
import TOD4_S1_ACTUAL_TEMPORAL_VERTICAL_TRUE_FIXED_TIME_MOVES_R5

open Set Function Topology
namespace EMClassification.Tod4
noncomputable section

/-- The uninterrupted true short motion and its negative clock
are inverse on their actual common open source, not on a
completed copy or a projected overlap. This produces exactly the
fixed-time open partial moves needed by the short quotient. -/
theorem actualS1_true_signed_restart_has_fixed_time_open_partial_moves
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (W : Set X) (Wo : IsOpen W) (R r : ℝ) (r0 : 0<r) (rR : 3*r≤R)
    (Φ : X×ℝ→X) (C : ContinuousOn Φ (W×ˢIcc (-R) R))
    (zero : ∀ x∈W,Φ (x,0)=x) (native : ActualS1RestartVerticalGerm W R Φ)
    (t : ℝ) (T : t∈Icc (-r) r) :
    ∃ e : OpenPartialHomeomorph X X,
      e.source=W∩(fun x=>Φ (x,t)) ⁻¹' W ∧
      e.target=W∩(fun x=>Φ (x,-t)) ⁻¹' W ∧
      (∀ x,e x=Φ (x,t)) ∧ (∀ x,e.symm x=Φ (x,-t)) := by
  have N : -t∈Icc (-r) r :=
    ⟨neg_le_neg T.2,by simpa only [neg_neg] using neg_le_neg T.1⟩
  have inc : Icc (-r) r⊆Icc (-R) R := by
    intro u U
    exact ⟨by linarith only [r0,rR,U.1],by linarith only [r0,rR,U.2]⟩
  let f (x : X) := Φ (x,t)
  let g (x : X) := Φ (x,-t)
  have fC : ContinuousOn f W := C.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun x X=>⟨X,inc T⟩)
  have gC : ContinuousOn g W := C.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun x X=>⟨X,inc N⟩)
  have fg (x : X) (H : x∈W∩f⁻¹'W) : g (f x)=x :=
    actualS1_original_pasted_signed_vertical_reverses_in_same_source W R r r0 rR Φ C zero native
      x H.1 (f x) H.2 t T rfl
  have gf (x : X) (H : x∈W∩g⁻¹'W) : f (g x)=x := by
    have A := actualS1_original_pasted_signed_vertical_reverses_in_same_source W R r r0 rR Φ C zero native
      x H.1 (g x) H.2 (-t) N rfl
    simpa only [neg_neg,f] using A
  let e : OpenPartialHomeomorph X X :=
    { toPartialEquiv :=
        { toFun := f, invFun := g, source := W∩f⁻¹'W, target := W∩g⁻¹'W
          map_source' := fun x H=>⟨H.2,show g (f x)∈W from (fg x H).symm ▸ H.1⟩
          map_target' := fun x H=>⟨H.2,show f (g x)∈W from (gf x H).symm ▸ H.1⟩
          left_inv' := fg, right_inv' := gf }
      open_source := fC.isOpen_inter_preimage Wo Wo
      open_target := gC.isOpen_inter_preimage Wo Wo
      continuousOn_toFun := fC.mono inter_subset_left
      continuousOn_invFun := gC.mono inter_subset_left }
  exact ⟨e,rfl,rfl,fun _=>rfl,fun _=>rfl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_signed_restart_has_fixed_time_open_partial_moves

