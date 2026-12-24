import TOD2_CORNER_GNC_ACTUAL_TIME_ORDER_RING_R2
import TOD2_CORNER_GNC_TRUE_EM_STRESS_TIME_VARIATION_R4

/-! The same physical Einstein–Maxwell stress has one full
transverse order of credit when ∂v g and ∂v F do. No additional
F derivative is spent in this algebraic source. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_time_flat_finite_sum
    {I:Type*} (s:Finset I) (u:I→SpaceTimeModel→ℝ)
    (O:Set SpaceTimeModel) (o:IsOpen O) (m:ℕ)
    (H:∀ i∈s,gncActualTimeFlatOrder O m (u i)) :
    gncActualTimeFlatOrder O m (fun z=>∑ i∈s,u i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using gnc_actual_time_flat_const O m 0
  | insert i s hi IH =>
    simp only [Finset.sum_insert hi]
    exact gnc_actual_time_flat_add _ _ O o m
      (H i (Finset.mem_insert_self i s))
      (IH fun j hj=>H j (Finset.mem_insert_of_mem hj))

theorem gnc_actual_time_flat_same_inverse_metric
    (g:Cov2) (O:Set SpaceTimeModel) (o:IsOpen O) (m:ℕ)
    (G:∀ a b:Ix4,gncActualTimeFlatOrder O m (fun z=>g z a b))
    (N:∀x∈O,(g x).det<0) (a b:Ix4) :
    gncActualTimeFlatOrder O m (fun z=>((g z)⁻¹) a b) := by
  let Q := fun z:SpaceTimeModel=>(g z)⁻¹
  let P := gncActualMetricTimeVariation g
  have Qs (a b:Ix4) := gnc_actual_same_metric_inverse_smooth_on g O o (fun a b=>(G a b).1) N a b
  have Ps (a b:Ix4) : ContDiffOn ℝ ∞ (fun z=>P z a b) O :=
    gnc_actual_smooth_partial_on_open _ O o (G a b).1 0
  let U := fun (d:Ix4) (z:SpaceTimeModel)=>∑ e:Ix4,Q z a e*P z e d
  have Us (d:Ix4) : ContDiffOn ℝ ∞ (U d) O :=
    ContDiffOn.sum fun e _=>(Qs a e).mul (Ps e d)
  have UV (d:Ix4) : gncRealSheetVanishBelow O (U d) m :=
    gnc_actual_real_sheet_finite_sum_filtration Finset.univ _ O o m
      (fun e _=>(Qs a e).mul (Ps e d))
      (fun e _=>gnc_actual_real_sheet_left_smooth_multiplier_filtration _ _ O o m
        (Qs a e) (Ps e d) (G e d).2)
  let V := fun z=>∑ d:Ix4,Q z d b*U d z
  have Vs : ContDiffOn ℝ ∞ V O := ContDiffOn.sum fun d _=>(Qs d b).mul (Us d)
  have VV : gncRealSheetVanishBelow O V m :=
    gnc_actual_real_sheet_finite_sum_filtration Finset.univ _ O o m
      (fun d _=>(Qs d b).mul (Us d))
      (fun d _=>gnc_actual_real_sheet_left_smooth_multiplier_filtration _ _ O o m
        (Qs d b) (Us d) (UV d))
  have E : EqOn (gncActualTimePartial (fun z=>Q z a b)) (fun z=>(-1)*V z) O := by
    intro x hx
    unfold gncActualTimePartial
    rw [gnc_actual_original_inverse_time_variation_exact g x (N x hx)
      (fun c d=>((G c d).1.contDiffAt (o.mem_nhds hx))) a b]
    change -(Q x*P x*Q x) a b=(-1)*V x
    simp only [V,Matrix.mul_apply,U,mul_comm]
    ring
  exact ⟨Qs a b,gnc_actual_real_sheet_filtration_preserved_by_open_germ _ _ O o E m
    (gnc_actual_real_sheet_scale_filtration (-1) V O o Vs m VV)⟩

theorem gnc_actual_time_flat_same_raised_Maxwell
    (g F:Cov2) (O:Set SpaceTimeModel) (o:IsOpen O) (m:ℕ)
    (Q:∀ a b:Ix4,gncActualTimeFlatOrder O m (fun z=>((g z)⁻¹) a b))
    (W:∀ a b:Ix4,gncActualTimeFlatOrder O m (fun z=>F z a b))
    (i j:Ix4) :
    gncActualTimeFlatOrder O m (fun z=>raiseTwo g F z i j) := by
  unfold raiseTwo
  apply gnc_actual_time_flat_finite_sum _ _ O o m
  intro a _
  apply gnc_actual_time_flat_finite_sum _ _ O o m
  intro b _
  exact gnc_actual_time_flat_mul _ _ O o m
    (gnc_actual_time_flat_mul _ _ O o m (Q i a) (Q j b)) (W a b)

theorem gnc_actual_time_flat_same_physical_Maxwell_stress
    (g F:Cov2) (O:Set SpaceTimeModel) (o:IsOpen O) (m:ℕ)
    (G:∀ a b:Ix4,gncActualTimeFlatOrder O m (fun z=>g z a b))
    (N:∀x∈O,(g x).det<0)
    (W:∀ a b:Ix4,gncActualTimeFlatOrder O m (fun z=>F z a b))
    (i j:Ix4) :
    gncActualTimeFlatOrder O m (fun z=>emStress g F z i j) := by
  have Q := gnc_actual_time_flat_same_inverse_metric g O o m G N
  have B := gnc_actual_time_flat_same_raised_Maxwell g F O o m Q W
  unfold emStress
  simp only [div_eq_mul_inv]
  apply gnc_actual_time_flat_sub _ _ O o m
  · apply gnc_actual_time_flat_finite_sum _ _ O o m
    intro a _
    apply gnc_actual_time_flat_finite_sum _ _ O o m
    intro b _
    exact gnc_actual_time_flat_mul _ _ O o m
      (gnc_actual_time_flat_mul _ _ O o m (W i a) (Q a b)) (W j b)
  · apply gnc_actual_time_flat_mul _ _ O o m
    · exact gnc_actual_time_flat_mul _ _ O o m (G i j) (gnc_actual_time_flat_const _ _ _)
    · apply gnc_actual_time_flat_finite_sum _ _ O o m
      intro a _
      apply gnc_actual_time_flat_finite_sum _ _ O o m
      intro b _
      exact gnc_actual_time_flat_mul _ _ O o m (W a b) (B a b)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_time_flat_same_inverse_metric
#print axioms EMClassification.WedgeEdge.gnc_actual_time_flat_same_physical_Maxwell_stress