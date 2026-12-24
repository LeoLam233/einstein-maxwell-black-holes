import C30RSeatSpin.OriginalPhysicalTheActualFiniteSubordinateAngularMovesHaveExactlyTheSumOfTheirTrueNativeTangentWritesAtZeroR2

/-! The derivative of the very same finite angular writer is joint in
physical time and the parameter. Use the actual moving chart wherever
the displacement is written. Off its closed support that move is the
identity. On their common open region the two derivative prices agree
by uniqueness, so there is no separately chosen boundary derivative. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

namespace ActualNativeSupportedAngularMove
variable {X Z E J : Type*} [TopologicalSpace X] [TopologicalSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {b : C(Z,X)}
local notation "Move" => ActualNativeSupportedAngularMove (E:=E) b

def trueNativeAngularReceivingDomain (S : List Move) (g : OpenPartialHomeomorph X E) : Set (ℝ×Z) :=
  actualFiniteOriginalAngularMoveDomain S ∩
    (actualFiniteOriginalAngularPointWriter S) ⁻¹' g.source

theorem trueNativeAngularReceivingDomain_isOpen (S : List Move) (g : OpenPartialHomeomorph X E) :
    IsOpen (trueNativeAngularReceivingDomain S g) := by
  obtain ⟨o,c,_⟩ := the_same_finite_original_angular_moves_have_one_open_continuous_domain_around_the_entire_zero_section S
  exact c.isOpen_inter_preimage o g.open_source

theorem the_finite_writer_of_the_same_original_local_moves_has_a_joint_continuous_physical_time_derivative_in_every_original_receiving_room
    (P : J → Move)
    (smooth : ∀ i j,ContDiffOn ℝ ∞ ((P j).room ∘ (P i).room.symm)
      ((P i).room.target ∩ (P i).room.symm ⁻¹' (P j).room.source))
    (L : List J) :
    ∀ j, ∃ V : ℝ×Z→E,
      ContinuousOn V (trueNativeAngularReceivingDomain (L.map P) (P j).room) ∧
      ∀ q ∈ trueNativeAngularReceivingDomain (L.map P) (P j).room,
        HasDerivAt (fun t : ℝ=>(P j).room (actualFiniteOriginalAngularPointWriter (L.map P) (t,q.2)))
          (V q) q.1 := by
  classical
  induction L with
  | nil =>
    intro j
    refine ⟨fun _=>0,continuousOn_const,?_⟩
    intro q _
    simpa only [List.map_nil,actualFiniteOriginalAngularPointWriter] using
      (hasDerivAt_const (x:=q.1) (c:=(P j).room (b q.2)))
  | cons h L ih =>
    intro j
    obtain ⟨Vj,Vjc,Vjd⟩ := ih j
    obtain ⟨Vh,Vhc,Vhd⟩ := ih h
    let G := P h
    let r := (P j).room
    let F := actualFiniteOriginalAngularPointWriter (L.map P)
    let D := actualFiniteOriginalAngularMoveDomain (L.map P)
    let O := trueNativeAngularReceivingDomain ((h::L).map P) r
    let p (q : ℝ×Z) := (q.1,q.2,F q)
    let w (q : ℝ×Z) := G.actualShiftSlot (p q)
    let U := O ∩ {q : ℝ×Z | q.2∉G.support}
    let W := O ∩ p ⁻¹' G.actualShiftChartDomain
    let H : E→E := r ∘ G.room.symm
    let T := G.room.target ∩ G.room.symm ⁻¹' r.source
    let V₁ (q : ℝ×Z) := fderiv ℝ H (w q) (Vh q+G.velocity q.2)
    let V (q : ℝ×Z) := if q.2∉G.support then Vj q else V₁ q
    have Oo : IsOpen O := trueNativeAngularReceivingDomain_isOpen _ _
    have oD : O ⊆ D := fun _ hq=>hq.1.1
    have Fc : ContinuousOn F D :=
      (the_same_finite_original_angular_moves_have_one_open_continuous_domain_around_the_entire_zero_section (L.map P)).2.1
    have pc : ContinuousOn p O :=
      continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk (Fc.mono oD))
    have Uo : IsOpen U := Oo.inter (G.supportClosed.isOpen_compl.preimage continuous_snd)
    have Wo : IsOpen W := pc.isOpen_inter_preimage Oo G.actual_angular_shift_domain_is_open
    have To : IsOpen T := G.room.symm.continuousOn.isOpen_inter_preimage G.room.open_target r.open_source
    have uw : U ∪ W = O := by
      apply Subset.antisymm
      · rintro q (hq|hq) <;> exact hq.1
      · intro q hq
        rcases hq.1.2 with off|inside
        · exact Or.inl ⟨hq,off⟩
        · exact Or.inr ⟨hq,inside⟩
    have readO (q : ℝ×Z) (hq : q∈O) : G.actualNativeMove (p q)∈r.source := hq.2
    have readU (q : ℝ×Z) (hq : q∈U) : q∈trueNativeAngularReceivingDomain (L.map P) r := by
      refine ⟨oD hq.1,?_⟩
      have a := readO q hq.1
      have ho : (p q).2.1∉G.support := hq.2
      rw [G.actual_native_move_off_its_own_support_leaves_the_same_original_point_fixed (p q) ho] at a
      exact a
    have readW (q : ℝ×Z) (hq : q∈W) :
        q∈trueNativeAngularReceivingDomain (L.map P) G.room ∧ w q∈T := by
      refine ⟨⟨oD hq.1,hq.2.1⟩,hq.2.2,?_⟩
      have a := readO q hq.1
      rw [G.actual_native_move_has_its_own_true_value_in_its_actual_chart_domain _ hq.2] at a
      exact a
    have ud (q : ℝ×Z) (hq : q∈U) :
        HasDerivAt (fun t : ℝ=>r (actualFiniteOriginalAngularPointWriter ((h::L).map P) (t,q.2)))
          (Vj q) q.1 := by
      have eq (t : ℝ) : r (actualFiniteOriginalAngularPointWriter ((h::L).map P) (t,q.2))=r (F (t,q.2)) :=
        congrArg r (G.actual_native_move_off_its_own_support_leaves_the_same_original_point_fixed
          (t,q.2,F (t,q.2)) hq.2)
      exact (Vjd q (readU q hq)).congr_of_eventuallyEq (Filter.Eventually.of_forall eq)
    have wd (q : ℝ×Z) (hq : q∈W) :
        HasDerivAt (fun t : ℝ=>r (actualFiniteOriginalAngularPointWriter ((h::L).map P) (t,q.2)))
          (V₁ q) q.1 := by
      have wD : HasDerivAt (fun t : ℝ=>w (t,q.2)) (Vh q+G.velocity q.2) q.1 := by
        exact (Vhd q (readW q hq).1).add (by
          simpa only [id_eq,one_smul] using (hasDerivAt_id q.1).smul_const (G.velocity q.2))
      have rD : DifferentiableAt ℝ H (w q) :=
        ((smooth h j).contDiffAt (To.mem_nhds (readW q hq).2)).differentiableAt (by simp)
      have ir : ContinuousAt (fun t : ℝ=>(t,q.2)) q.1 :=
        (continuous_id.prodMk continuous_const).continuousAt
      have near : ∀ᶠ t in 𝓝 q.1,(t,q.2)∈W := ir (Wo.mem_nhds hq)
      have eq : (fun t : ℝ=>r (actualFiniteOriginalAngularPointWriter ((h::L).map P) (t,q.2)))
          =ᶠ[𝓝 q.1] (fun t=>H (w (t,q.2))) := by
        filter_upwards [near] with t ht
        change r (G.actualNativeMove (p (t,q.2)))=r (G.room.symm (w (t,q.2)))
        rw [G.actual_native_move_has_its_own_true_value_in_its_actual_chart_domain _ ht.2]
      exact (rD.hasFDerivAt.comp_hasDerivAt q.1 wD).congr_of_eventuallyEq eq
    have vU (q : ℝ×Z) (hq : q∈U) : V q=Vj q := if_pos hq.2
    have vW (q : ℝ×Z) (hq : q∈W) : V q=V₁ q := by
      by_cases inside : q.2 ∈ G.support
      · exact if_neg (not_not_intro inside)
      · have hu : q∈U := ⟨hq.1,inside⟩
        exact (vU q hu).trans ((ud q hu).unique (wd q hq))
    have CU : ContinuousOn V U := (Vjc.mono readU).congr vU
    have wc : ContinuousOn w W :=
      G.actual_angular_shift_is_continuous_in_its_own_original_source.comp
        (pc.mono inter_subset_left) (fun _ hq=>hq.2.1)
    have transC : ContinuousOn (fderiv ℝ H) T :=
      (smooth h j).continuousOn_fderiv_of_isOpen To (by simp : (1:ℕ∞ω)≤∞)
    have CV₁ : ContinuousOn V₁ W :=
      (transC.comp wc (fun q hq=>(readW q hq).2)).clm_apply
        ((Vhc.mono (fun q hq=>(readW q hq).1)).add ((G.velocity.continuous.comp continuous_snd).continuousOn))
    have CW : ContinuousOn V W := CV₁.congr vW
    have complete : ContinuousOn V O := by
      rw [←uw]
      exact CU.union_of_isOpen CW Uo Wo
    refine ⟨V,complete,?_⟩
    intro q hq
    have all : q∈U∪W := uw.symm ▸ hq
    rcases all with a|a
    · rw [vU q a]
      exact ud q a
    · rw [vW q a]
      exact wd q a

#print axioms the_finite_writer_of_the_same_original_local_moves_has_a_joint_continuous_physical_time_derivative_in_every_original_receiving_room
end ActualNativeSupportedAngularMove
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
