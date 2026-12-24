import C30RSeatSpin.OriginalPhysicalTheActualCircleArcMarkingExtendsItsIntervalIdentificationThroughItsOwnMissingPointR2

/-! The two actual copies of an embedded compact rim arc have the same
marked parameter. Choose an omitted point on each rim. In the resulting
true punctured real lines, the two copies are ordinary compact connected
intervals. Their given point-to-point identification extends to the
whole physical boundary with no reparametrisation on the common arc. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology OnePoint
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem the_given_proper_compact_actual_rim_arc_is_an_exact_closed_interval_in_its_own_punctured_real_line
    {a b : ℝ} (ab : a≤b) (u : Icc a b→ActualAngularDiskRim)
    (uc : Continuous u) (ui : Injective u) (p : ActualAngularDiskRim) (miss : p∉range u) :
    ∃ l r : ℝ,l≤r ∧
      ∃ (H : OnePoint ℝ≃ₜ ActualAngularDiskRim) (T : Icc a b≃ₜ Icc l r),
        H ∞=p ∧ ∀ t,H ((T t).val : OnePoint ℝ)=u t := by
  classical
  obtain ⟨H,point⟩ := the_actual_round_rim_is_the_one_point_compactification_of_its_real_line_with_the_given_physical_point_at_infinity p
  let z (t : Icc a b) := H.symm (u t)
  have notAt (t : Icc a b) : z t≠∞ := by
    intro ht
    have same : u t=p := by
      change H.symm (u t)=∞ at ht
      have b := congrArg H ht
      rwa [H.apply_symm_apply,point] at b
    exact miss ⟨t,same⟩
  have out (t : Icc a b) : ∃ s : ℝ,(s:OnePoint ℝ)=z t := by
    have h : z t∈({∞}:Set (OnePoint ℝ))ᶜ := notAt t
    rwa [OnePoint.compl_infty] at h
  let f (t : Icc a b) := Classical.choose (out t)
  have read (t : Icc a b) : (f t : OnePoint ℝ)=z t := Classical.choose_spec (out t)
  have fc : Continuous f := by
    apply ((OnePoint.isOpenEmbedding_coe (X:=ℝ)).isInducing.continuous_iff).2
    exact (H.symm.continuous.comp uc).congr (fun t=>(read t).symm)
  have fi : Injective f := by
    intro x y h
    apply ui
    apply H.symm.injective
    change z x=z y
    rw [←read x,←read y,h]
  let l := sInf (range f)
  let r := sSup (range f)
  letI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : ConnectedSpace (Icc a b) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc ab)
  have eq : range f=Icc l r := eq_Icc_of_connected_compact (isConnected_range fc) (isCompact_range fc)
  have lr : l≤r := by
    have h : (Icc l r).Nonempty := eq ▸ Set.range_nonempty f
    exact nonempty_Icc.mp h
  let A := Equiv.ofInjective f fi
  have cA : Continuous A := fc.subtype_mk _
  let T := cA.homeoOfEquivCompactToT2.trans (Homeomorph.setCongr eq)
  refine ⟨l,r,lr,H,T,point,?_⟩
  intro t
  change H (f t : OnePoint ℝ)=u t
  rw [read]
  exact H.apply_symm_apply (u t)

theorem actual_two_proper_round_rim_arcs_with_one_common_interval_parameter_are_matched_pointwise_by_one_homeomorphism
    {a b : ℝ} (ab : a≤b) (u v : Icc a b→ActualAngularDiskRim)
    (uc : Continuous u) (vc : Continuous v) (ui : Injective u) (vi : Injective v)
    (p q : ActualAngularDiskRim) (offP : p∉range u) (offQ : q∉range v) :
    ∃ F : ActualAngularDiskRim≃ₜ ActualAngularDiskRim,F p=q ∧ ∀ t,F (u t)=v t := by
  obtain ⟨l,r,lr,U,A,payA,readA⟩ :=
    the_given_proper_compact_actual_rim_arc_is_an_exact_closed_interval_in_its_own_punctured_real_line ab u uc ui p offP
  obtain ⟨s,t,_,V,B,payB,readB⟩ :=
    the_given_proper_compact_actual_rim_arc_is_an_exact_closed_interval_in_its_own_punctured_real_line ab v vc vi q offQ
  obtain ⟨F,tip,read⟩ :=
    the_actual_two_compact_marked_lines_transport_their_closed_interval_arc_by_an_infinity_preserving_rim_homeomorphism
      lr U V (A.symm.trans B)
  refine ⟨F,by rw [←payA,←payB]; exact tip,?_⟩
  intro x
  rw [←readA x,read]
  change V ((B (A.symm (A x))).val : OnePoint ℝ)=v x
  rw [A.symm_apply_apply]
  exact readB x

#print axioms the_given_proper_compact_actual_rim_arc_is_an_exact_closed_interval_in_its_own_punctured_real_line
#print axioms actual_two_proper_round_rim_arcs_with_one_common_interval_parameter_are_matched_pointwise_by_one_homeomorphism
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
