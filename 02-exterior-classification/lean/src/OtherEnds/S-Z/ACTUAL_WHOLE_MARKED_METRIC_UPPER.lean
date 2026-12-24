import DOC_ACTUAL_END_METRIC_READ_R3
import DOC_ACTUAL_AF_QUADRATIC_FLOOR_R2
open Set Filter Function
open scoped Topology Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A single upper physical length price holds on the *entire* original
marked site, including labels approaching its inner coordinate sphere.
This uses the original falloff at all r>R₀ and R₀>0, not later
smallness from the remote strict metric floor. -/
theorem ClassificationInput.other_end_actual_whole_marked_metric_uniform_upper
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) :
    ∃ C > 0, ∀ x : SpaceModel, E.R₀ < ‖x‖ → ∀ v : SpaceModel,
      H.g (E.ι x) (mfderiv CutModel STModel E.ι x v)
        (mfderiv CutModel STModel E.ι x v) ≤ C * ‖v‖^2 := by
  classical
  choose a ha hA using E.af.2.1
  let B := ∑ i : Ix3, ∑ j : Ix3, (a i j * E.R₀ ^ (-E.exponent) + 1)
  have hB₀ (i j : Ix3) : 0 < a i j * E.R₀ ^ (-E.exponent) + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (ha i j).le (Real.rpow_nonneg E.R₀_pos.le _)) zero_lt_one
  have hB : 0 < B := by
    unfold B
    exact Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => hB₀ i j)
      Finset.univ_nonempty) Finset.univ_nonempty
  refine ⟨B,hB,?_⟩
  intro x hx v
  have hSmooth := E.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
  rw [← endH_quadratic_is_actual H.g E.ι x hSmooth v]
  have hpow : ‖x‖ ^ (-E.exponent) ≤ E.R₀ ^ (-E.exponent) :=
    Real.rpow_le_rpow_of_nonpos E.R₀_pos hx.le (neg_nonpos.mpr E.af.1.le)
  have hEntry (i j : Ix3) : |endH H.g E.ι x i j| ≤ a i j * E.R₀ ^ (-E.exponent) + 1 := by
    let δ : ℝ := if i=j then 1 else 0
    have hh : |endH H.g E.ι x i j - δ| ≤ a i j * ‖x‖ ^ (-E.exponent) := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.cast_zero,sub_zero,δ] using
        hA i j x hx 0 (Nat.zero_le 2)
    have hδ : |δ| ≤ 1 := by by_cases hij : i=j <;> simp [δ,hij]
    have htri := abs_add_le (endH H.g E.ι x i j-δ) δ
    rw [sub_add_cancel] at htri
    exact htri.trans (add_le_add (hh.trans (mul_le_mul_of_nonneg_left hpow (ha i j).le)) hδ)
  have hSlot (i : Ix3) : |v i| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  calc
    _ ≤ ∑ i : Ix3, ∑ j : Ix3, (a i j * E.R₀ ^ (-E.exponent) + 1) * ‖v‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul,mul_assoc,pow_two]
      exact mul_le_mul (hEntry i j)
        (mul_le_mul (hSlot i) (hSlot j) (abs_nonneg _) (norm_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hB₀ i j).le
    _ = B * ‖v‖^2 := by simp only [B,Finset.sum_mul]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_whole_marked_metric_uniform_upper
