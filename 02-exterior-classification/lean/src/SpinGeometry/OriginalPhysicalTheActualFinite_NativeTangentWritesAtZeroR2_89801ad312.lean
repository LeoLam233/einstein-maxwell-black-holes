import C30RSeatSpin.OriginalPhysicalAFiniteFamilyOfActualAngularChartMovesGivesOneContinuousOriginalPointWriterNearTheWholeZeroSection

/-! The finite supported angular construction has exactly the sum of
its own direction columns, measured in any genuine original receiving
chart at the same base point. Inactive charts contribute zero. On an
active chart both derivative columns are those of the same actual
transition and its inverse at the original point. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace ActualNativeSupportedAngularMove
variable {X Z E : Type*} [TopologicalSpace X] [TopologicalSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : C(Z,X)}
local notation "Move" => ActualNativeSupportedAngularMove (E:=E) b

theorem the_actual_finite_angular_point_writer_is_continuous_in_its_physical_time_at_the_real_base_point
    (S : List Move) (z : Z) :
    ContinuousAt (fun t : ℝ=>actualFiniteOriginalAngularPointWriter S (t,z)) 0 := by
  obtain ⟨Oo,C,zero,_⟩ := the_same_finite_original_angular_moves_have_one_open_continuous_domain_around_the_entire_zero_section S
  have hh : ContinuousAt (actualFiniteOriginalAngularPointWriter S) (0,z) :=
    (C _ (zero z)).continuousAt (Oo.mem_nhds (zero z))
  let i (t : ℝ) : ℝ×Z := (t,z)
  have hi : ContinuousAt i 0 := (continuous_id.prodMk continuous_const).continuousAt
  have hh' : ContinuousAt (actualFiniteOriginalAngularPointWriter S) (i 0) := hh
  exact hh'.comp hi

theorem the_derivative_of_the_same_finite_original_angular_writer_is_the_sum_of_the_unchanged_physical_velocity_columns
    (S : List Move) (z : Z) (g : OpenPartialHomeomorph X E) (gg : b z∈g.source)
    (J K : Move→E→L[ℝ]E)
    (charts : ∀ M∈S,z∈M.support →
      HasFDerivAt (M.room ∘ g.symm) (J M) (g (b z)) ∧
      HasFDerivAt (g ∘ M.room.symm) (K M) (M.room (b z)) ∧
      ∀v : E,K M (J M v)=v) :
    HasDerivAt (fun t : ℝ=>g (actualFiniteOriginalAngularPointWriter S (t,z)))
      ((S.map (fun M=>K M (M.velocity z))).sum) 0 := by
  classical
  induction S with
  | nil =>
    simpa only [actualFiniteOriginalAngularPointWriter,List.map_nil,List.sum_nil] using
      (hasDerivAt_const (x:=0) (c:=g (b z)))
  | cons head tail ih =>
    let p (t : ℝ) := actualFiniteOriginalAngularPointWriter tail (t,z)
    let v := ((tail.map (fun M=>K M (M.velocity z))).sum)
    have hd : HasDerivAt (fun t=>g (p t)) v 0 :=
      ih (fun M hh hz=>charts M (List.mem_cons_of_mem _ hh) hz)
    have p0 : p 0=b z :=
      (the_same_finite_original_angular_moves_have_one_open_continuous_domain_around_the_entire_zero_section tail).2.2.2 z
    have pc : ContinuousAt p 0 :=
      the_actual_finite_angular_point_writer_is_continuous_in_its_physical_time_at_the_real_base_point tail z
    change HasDerivAt (fun t : ℝ=>g (head.actualNativeMove (t,z,p t))) (K head (head.velocity z)+v) 0
    by_cases h : z∈head.support
    · obtain ⟨Jd,Kd,inverse⟩ := charts head (List.mem_cons_self) h
      have hpG : ∀ᶠ t in 𝓝 (0:ℝ),p t∈g.source := pc (by
        rw [p0]
        exact g.open_source.mem_nhds gg)
      have eSource : b z∈head.room.source := head.reads z h
      have hpE : ∀ᶠ t in 𝓝 (0:ℝ),p t∈head.room.source := pc (by
        rw [p0]
        exact head.room.open_source.mem_nhds eSource)
      have Jd' : HasFDerivAt (head.room ∘ g.symm) (J head) (g (p 0)) := p0.symm ▸ Jd
      have ho : (fun t : ℝ=>head.room (p t))=ᶠ[𝓝 0] (fun t=>(head.room ∘ g.symm) (g (p t))) :=
        hpG.mono (fun t ht=>(congrArg head.room (g.left_inv ht)).symm)
      have pE : HasDerivAt (fun t : ℝ=>head.room (p t)) (J head v) 0 :=
        (Jd'.comp_hasDerivAt 0 hd).congr_of_eventuallyEq ho
      let w (t : ℝ) := head.room (p t)+t•head.velocity z
      have w0 : w 0=head.room (b z) := by simp [w,p0]
      have wD : HasDerivAt w (J head v+head.velocity z) 0 := by
        exact pE.add (by simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const (head.velocity z))
      have dest : ∀ᶠ t in 𝓝 (0:ℝ),w t∈head.room.target :=
        wD.continuousAt (by rw [w0]; exact head.room.open_target.mem_nhds (head.room.map_source eSource))
      have eq : (fun t : ℝ=>g (head.actualNativeMove (t,z,p t)))=ᶠ[𝓝 0]
          (fun t=>(g ∘ head.room.symm) (w t)) := by
        filter_upwards [hpE,dest] with t ht ht'
        have trueIn : (t,z,p t)∈head.actualShiftChartDomain := ⟨ht,ht'⟩
        rw [head.actual_native_move_has_its_own_true_value_in_its_actual_chart_domain _ trueIn]
        rfl
      have Kd' : HasFDerivAt (g ∘ head.room.symm) (K head) (w 0) := w0.symm ▸ Kd
      have res := (Kd'.comp_hasDerivAt 0 wD).congr_of_eventuallyEq eq
      simpa only [map_add,inverse,add_comm] using res
    · have eq (t : ℝ) : g (head.actualNativeMove (t,z,p t))=g (p t) :=
        congrArg g (head.actual_native_move_off_its_own_support_leaves_the_same_original_point_fixed _ h)
      simpa only [head.off z h,map_zero,zero_add] using
        (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall eq))

end ActualNativeSupportedAngularMove
#print axioms ActualNativeSupportedAngularMove.the_derivative_of_the_same_finite_original_angular_writer_is_the_sum_of_the_unchanged_physical_velocity_columns
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
