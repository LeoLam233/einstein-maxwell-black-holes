import DOC_ACTUAL_END_METRIC_READ_R3
import DOC_ACTUAL_AF_QUADRATIC_FLOOR_R2
import TOD6_OTHER_END_ACTUAL_ORDINARY_NORMAL_THREE_AXES_CONTRADICTION_R2
open Set Filter Function
open scoped Topology Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- One true unit normal of the actual marked slice has a sizeable
Cartesian component arbitrarily far. The lower norm used in the
three-axis contradiction comes directly from the same local h,
not a fixed Euclidean normalization of the original normal. -/
theorem ClassificationInput.other_end_actual_far_physical_unit_normal_has_large_cartesian_component
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) :
    ∃ R ≥ E.R₀, ∀ x : SpaceModel, R < ‖x‖ → ∀ v : SpaceModel,
      H.g (E.ι x) (mfderiv CutModel STModel E.ι x v)
        (mfderiv CutModel STModel E.ι x v) = 1 → ∃ i : Ix3, 1/3 < |v i| := by
  classical
  obtain ⟨R,hR,hC⟩ := E.af.common_zeroth_radius (δ:=1/27) (by norm_num)
  refine ⟨R,hR,?_⟩
  intro x hx v hv
  have he : E.R₀ < ‖x‖ := hR.trans_lt hx
  have hSmooth := E.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds he)
  let c : Ix3 → Ix3 → ℝ := fun i j => if i=j then 1 else 0
  have hBase : (∑ i : Ix3, ∑ j : Ix3, c i j * v i * v j) = ‖v‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [c,pow_two]
    · intro j _ hj
      simp [c,Ne.symm hj]
    · intro h₀
      exact (h₀ (Finset.mem_univ i)).elim
  have hComp (i : Ix3) : |v i| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hSlot (i j : Ix3) : (endH H.g E.ι x i j-c i j) * v i * v j ≤
      (1/27:ℝ)*‖v‖^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,mul_assoc,pow_two]
    exact mul_le_mul (hC x hx i j).1
      (mul_le_mul (hComp i) (hComp j) (abs_nonneg _) (norm_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  have hSum : (∑ i : Ix3, ∑ j : Ix3, (endH H.g E.ι x i j-c i j) * v i * v j) ≤
      (1/3:ℝ)*‖v‖^2 := by
    calc
      _ ≤ ∑ _i : Ix3, ∑ _j : Ix3, (1/27:ℝ)*‖v‖^2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hSlot i j
      _ = _ := by simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]; ring
  simp only [sub_mul,Finset.sum_sub_distrib,hBase] at hSum
  rw [endH_quadratic_is_actual H.g E.ι x hSmooth v,hv] at hSum
  have hNorm : (3/4:ℝ) ≤ ‖v‖^2 := by linarith
  by_contra! hSmall
  exact other_end_original_unit_normal_not_all_three_small v hNorm hSmall

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_far_physical_unit_normal_has_large_cartesian_component
