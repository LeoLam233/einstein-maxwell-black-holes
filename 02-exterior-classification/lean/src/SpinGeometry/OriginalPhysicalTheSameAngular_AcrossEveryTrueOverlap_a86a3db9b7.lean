import C30RSeatSpin.OriginalPhysicalTheSameSimplyConnectedAngularCarrierOrientsItsOwnActualChartDifferentialsR3
import C30RSeatSpin.OriginalPhysicalTwoTrueOrientedAngularFramesReadTheirOwnContinuousPlaneCoefficientsAndEveryAngleOnTheirOverlapR2

/-! No new identification of tangent spaces is inserted between an
angular rechart and the actual frame comparison. Its true derivative
is the exact coordinate change of the two tangent-bundle inverses.
Consequently it preserves the very same metric and the chosen real
orientation on each genuine overlap. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Topology Bundle
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ang" => OriginalNativeAnglePlane
local notation "Jℝ" => 𝓘(ℝ,OriginalNativeAnglePlane)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Ang X] [IsManifold Jℝ ∞ X]
local notation "TX" => TangentBundle Jℝ X

theorem actual_native_angular_tangent_rows_are_the_same_true_chart_derivatives_from_the_own_base_room
    (p : X) (z : TX) :
    (actualNativeAngularTangentTrivialization p z).2 =
      actualNativeAngularRechartDerivative z.1 p z.1 z.2 := by
  have full : range Jℝ = (univ : Set Ang) := by
    ext y
    exact ⟨fun _=>mem_univ _,fun _=>⟨y,rfl⟩⟩
  change (trivializationAt Ang (TangentSpace Jℝ) p z).2=_
  rw [TangentBundle.trivializationAt_apply]
  change fderivWithin ℝ ((chartAt Ang p) ∘ (chartAt Ang z.1).symm)
    (range Jℝ) (chartAt Ang z.1 z.1) z.2=_
  rw [full,fderivWithin_univ]
  rfl

theorem the_actual_angular_rechart_derivative_carries_the_identical_physical_tangent_inverse_from_one_true_room_to_the_other
    (i j x : X) (hi : x∈(chartAt Ang i).source) (hj : x∈(chartAt Ang j).source) (v : Ang) :
    actualNativeAngularTangentInverse j x (actualNativeAngularRechartDerivative i j x v) =
      actualNativeAngularTangentInverse i x v := by
  let T₁ := actualNativeAngularTangentTrivialization i
  let T₂ := actualNativeAngularTangentTrivialization j
  let z : TX := actualNativeAngularTangentInverse i x v
  have zx : z.1=x := rfl
  have one : (T₁ z).2=v := congrArg Prod.snd (T₁.apply_mk_symm (show x∈T₁.baseSet from hi) v)
  have both : (T₂ z).2=actualNativeAngularRechartDerivative i j x ((T₁ z).2) := by
    change (actualNativeAngularTangentTrivialization j z).2=_
    rw [actual_native_angular_tangent_rows_are_the_same_true_chart_derivatives_from_the_own_base_room]
    change actualNativeAngularRechartDerivative z.1 j z.1 z.2 =
      actualNativeAngularRechartDerivative i j x ((actualNativeAngularTangentTrivialization i z).2)
    rw [actual_native_angular_tangent_rows_are_the_same_true_chart_derivatives_from_the_own_base_room]
    have d := actual_native_angular_derivatives_compose_on_the_same_true_triple_intersection
      z.1 i j z.1 (mem_chart_source Ang z.1) (show z.1∈(chartAt Ang i).source from hi)
      (show z.1∈(chartAt Ang j).source from hj)
    exact DFunLike.congr_fun d z.2
  rw [one] at both
  change Bundle.TotalSpace.mk x (T₂.symm x (actualNativeAngularRechartDerivative i j x v))=z
  rw [←both]
  have h : T₂.symm z.1 (T₂ z).2=z.2 := T₂.symm_proj_apply z (show z.1∈T₂.baseSet from hj)
  exact congrArg (Bundle.TotalSpace.mk x) h

theorem the_two_actual_old_angular_rooms_read_exactly_the_same_true_metric_after_their_actual_derivative_change
    (γ : X→Ang→L[ℝ] Ang→L[ℝ]ℝ)
    (K : X→Ang→Ang→L[ℝ] Ang→L[ℝ]ℝ)
    (read : ∀ p x,x∈(chartAt Ang p).source → ∀u v : Ang,
      γ x (mfderiv Jℝ Jℝ (chartAt Ang p).symm (chartAt Ang p x) u)
        (mfderiv Jℝ Jℝ (chartAt Ang p).symm (chartAt Ang p x) v)=K p (chartAt Ang p x) u v)
    (i j x : X) (hi : x∈(chartAt Ang i).source) (hj : x∈(chartAt Ang j).source) (u v : Ang) :
    let D := actualNativeAngularRechartDerivative i j x
    K j (chartAt Ang j x) (D u) (D v)=K i (chartAt Ang i x) u v := by
  intro D
  have natural (p : X) (hp : x∈(chartAt Ang p).source) (u v : Ang) :
      γ x (actualNativeAngularTangentInverse p x u).2 (actualNativeAngularTangentInverse p x v).2 =
        K p (chartAt Ang p x) u v := by
    rw [(actual_native_tangent_columns_in_the_old_angular_room_and_the_inverse_are_the_real_two_chart_derivatives p x hp u
      (actualNativeAngularTangentInverse p x u) rfl).1,
      (actual_native_tangent_columns_in_the_old_angular_room_and_the_inverse_are_the_real_two_chart_derivatives p x hp v
      (actualNativeAngularTangentInverse p x v) rfl).1]
    exact read p x hp u v
  rw [←natural j hj (D u) (D v),←natural i hi u v]
  change γ x (actualNativeAngularTangentInverse j x (actualNativeAngularRechartDerivative i j x u)).2
    (actualNativeAngularTangentInverse j x (actualNativeAngularRechartDerivative i j x v)).2=_
  rw [the_actual_angular_rechart_derivative_carries_the_identical_physical_tangent_inverse_from_one_true_room_to_the_other i j x hi hj u,
    the_actual_angular_rechart_derivative_carries_the_identical_physical_tangent_inverse_from_one_true_room_to_the_other i j x hi hj v]

theorem actual_native_angular_pair_determinant_reads_the_actual_two_column_derivative_factor
    (L : Ang→L[ℝ]Ang) (u v : Ang) :
    actualNativeAngularPairDet (L u) (L v) = actualNativeAngularTwoColumnDet L*actualNativeAngularPairDet u v := by
  have ex (w : Ang) : w=w.1 • ((1,0):Ang)+w.2 • ((0,1):Ang) := by ext <;> simp
  have e (w : Ang) : L w=w.1 • L (1,0)+w.2 • L (0,1) := by
    conv_lhs => rw [ex w]
    rw [map_add,map_smul,map_smul]
  have f (r : ℝ) (w : Ang) : (r•w).1=r*w.1 := rfl
  have g (r : ℝ) (w : Ang) : (r•w).2=r*w.2 := rfl
  simp only [actualNativeAngularPairDet,actualNativeAngularTwoColumnDet,e u,e v,Prod.fst_add,Prod.snd_add,f,g]
  ring

theorem the_original_two_hands_and_the_real_positive_change_preserve_the_orientation_of_the_two_actual_angular_pairs
    (L : Ang→L[ℝ]Ang) (a b u v : Ang) (ε δ : ℝ)
    (hε : ε*ε=1) (hδ : δ*δ=1)
    (x : 0<ε*actualNativeAngularPairDet a b) (y : 0<δ*actualNativeAngularPairDet u v)
    (changePositive : 0<ε*(actualNativeAngularTwoColumnDet L*δ)) :
    0<actualNativeAngularPairDet a b*actualNativeAngularPairDet (L u) (L v) := by
  rw [actual_native_angular_pair_determinant_reads_the_actual_two_column_derivative_factor]
  have eq :
      (ε*actualNativeAngularPairDet a b)*(ε*(actualNativeAngularTwoColumnDet L*δ))*
        (δ*actualNativeAngularPairDet u v) =
      (ε*ε)*(δ*δ)*(actualNativeAngularPairDet a b*(actualNativeAngularTwoColumnDet L*actualNativeAngularPairDet u v)) := by ring
  rw [hε,hδ,one_mul,one_mul] at eq
  exact eq ▸ mul_pos (mul_pos x changePositive) y

#print axioms the_actual_angular_rechart_derivative_carries_the_identical_physical_tangent_inverse_from_one_true_room_to_the_other
#print axioms the_two_actual_old_angular_rooms_read_exactly_the_same_true_metric_after_their_actual_derivative_change
#print axioms the_original_two_hands_and_the_real_positive_change_preserve_the_orientation_of_the_two_actual_angular_pairs
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
