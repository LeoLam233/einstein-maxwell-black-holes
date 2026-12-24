import TOD2_REALIZATION_ACTUAL_MP_CARTESIAN_ANNULAR_EXACT_TAILS_R5
import TOD2_REALIZATION_ACTUAL_SEPARATED_OPEN_LABELS_ARE_COMPONENTS
import TOD2_REALIZATION_ACTUAL_CO_FINAL_COMPONENTS_EXACT_END_EQUIV_R4

/-! Every literal topological end of the original punctured Euclidean
cut is either the same outer far end or the same original labelled
puncture, and these labels give the same side in every core. -/
namespace EMClassification.ConverseGlue
open Set Function Metric Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

theorem actual_native_subtype_label_preconnected_and_nonempty
    {X:Type*} [TopologicalSpace X] (p:X→Prop) (A:Set X)
    (sub:∀x∈A,p x) (co:IsPreconnected A) (ne:A.Nonempty) :
    IsPreconnected ((Subtype.val : Subtype p→X) ⁻¹' A) ∧
      ((Subtype.val : Subtype p→X) ⁻¹' A).Nonempty := by
  let Y:=Subtype (fun x:X=>x∈A)
  let f:=fun x:Y=>(⟨x.val,sub x.val x.property⟩:Subtype p)
  have fC : Continuous f:=continuous_subtype_val.subtype_mk _
  have r : range f = (Subtype.val : Subtype p→X) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro X
      refine ⟨⟨x.val,X⟩,?_⟩
      exact Subtype.ext (rfl)
  let _ : PreconnectedSpace Y := isPreconnected_iff_preconnectedSpace.mp co
  rw [←r]
  obtain ⟨x,X⟩:=ne
  let z:Y:=⟨x,X⟩
  exact ⟨isPreconnected_range fC,⟨f z,⟨z,rfl⟩⟩⟩

theorem actual_original_punctured_Cartesian_cut_has_exactly_original_labelled_ends
    {I:Type*} [Fintype I] (c:I→SpaceModel) (R d:ℝ) (R0:0≤R) (d0:0<d)
    (far:∀j,‖c j‖+d≤R) (sep:∀i j,i≠j→2*d≤dist (c i) (c j)) :
    ∃E:Option I≃TopologicalEnd (ActualMPOriginalCartesianPunctures c),
      ∀i n,(E i).side ⟨actualMPCartesianAnnularCore c R d n,
        actual_mp_Cartesian_annular_core_is_compact c R d d0 n⟩=actualMPAnnularTail c R d n i := by
  let K : ℕ→{W:Set (ActualMPOriginalCartesianPunctures c) // IsCompact W} :=
    fun n=>⟨actualMPCartesianAnnularCore c R d n,
    actual_mp_Cartesian_annular_core_is_compact c R d d0 n⟩
  have mono : ∀n m,n≤m→(K n).val⊆(K m).val :=
    fun _ _ h=>actual_mp_Cartesian_annular_core_monotone c R d d0.le h
  have cf : ∀V:{W:Set (ActualMPOriginalCartesianPunctures c) // IsCompact W},∃n,V.val⊆(K n).val :=
    fun V=>actual_mp_Cartesian_annular_core_is_cofinal c R d V.val V.property
  have CN (n:ℕ) (i:Option I) : IsPreconnected (actualMPAnnularTail c R d n i) ∧
      (actualMPAnnularTail c R d n i).Nonempty := by
    apply actual_native_subtype_label_preconnected_and_nonempty (fun x:SpaceModel=>∀j,x≠c j)
      (actualMPAnnularTailAmbient c R d n i)
      (actual_mp_annular_tail_ambient_avoids_all_centres c R d d0 far sep n i)
    rcases i with _|i
    · exact actual_marked_AF_tail_is_preconnected _ (by positivity)
    · exact actual_punctured_Cartesian_ball_is_preconnected _ _
    rcases i with _|i
    · let a:ℝ:=R+(n:ℝ)+1
      refine ⟨a • EuclideanSpace.single (0:Fin 3) (1:ℝ),?_⟩
      have e : ‖EuclideanSpace.single (0:Fin 3) (1:ℝ)‖=1 := by simp only [PiLp.norm_single,Real.norm_eq_abs,abs_one]
      change R+(n:ℝ)<‖a • EuclideanSpace.single (0:Fin 3) (1:ℝ)‖
      have a0 : 0<a := by dsimp [a];positivity
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos a0,e,mul_one]
      dsimp [a]
      linarith
    · exact actual_punctured_Cartesian_ball_nonempty _ _
        (actual_mp_core_hole_radius_positive d d0 n)
  have comp (n:ℕ) : ∀i,∃x∈(K n).valᶜ,actualMPAnnularTail c R d n i =
      connectedComponentIn (K n).valᶜ x := by
    have C:=actual_mp_annular_tail_cover_and_disjoint c R d d0 far sep n
    apply actual_disjoint_open_preconnected_labels_are_components _ _
      (fun i=>(actual_mp_annular_tail_ambient_open c R d n i).preimage continuous_subtype_val)
      (fun i=>(CN n i).1) (fun i=>(CN n i).2) C.1 C.2.1 C.2.2
  exact actual_native_marked_cofinal_components_are_exactly_all_original_ends K mono cf
    (actualMPAnnularTail c R d) (actual_mp_annular_tail_antitone c R d d0.le) comp
    (fun n=>(actual_mp_annular_tail_cover_and_disjoint c R d d0 far sep n).2.1)
    (fun n=>(actual_mp_annular_tail_cover_and_disjoint c R d d0 far sep n).2.2)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_native_subtype_label_preconnected_and_nonempty
#print axioms EMClassification.ConverseGlue.actual_original_punctured_Cartesian_cut_has_exactly_original_labelled_ends
