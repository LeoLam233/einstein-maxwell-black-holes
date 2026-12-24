import TOD6_OTHER_END_ACTUAL_UNIT_NORMAL_LARGE_CARTESIAN_COMPONENT
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2
open Set Filter Function
open scoped Topology Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Unit vectors in the actual spaced cut metric become Euclidean
unit vectors on any escaping sequence in the same marked end.
This is not an extra normalization of the two physical null lines. -/
theorem ClassificationInput.other_end_actual_physical_unit_directions_have_euclidean_unit_limit
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x v : ℕ → SpaceModel)
    (hX : Tendsto (fun n => ‖x n‖) atTop atTop)
    (hV : ∀ᶠ n in atTop, H.g (E.ι (x n)) (mfderiv CutModel STModel E.ι (x n) (v n))
      (mfderiv CutModel STModel E.ι (x n) (v n)) = 1) :
    Tendsto (fun n => ‖v n‖) atTop (𝓝 1) := by
  classical
  obtain ⟨b,hb,hFloor⟩ := H.other_end_arbitrary_metricFloor E
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR,hC⟩ := E.af.common_zeroth_radius (δ:=ε/72) (by positivity)
  filter_upwards [hV,hX.eventually (eventually_gt_atTop b),hX.eventually (eventually_gt_atTop R)] with n hv hn hnR
  let w := v n
  have hF := hFloor (x n) hn w
  change H.g (E.ι (x n)) (mfderiv CutModel STModel E.ι (x n) w)
    (mfderiv CutModel STModel E.ι (x n) w) = 1 at hv
  rw [hv] at hF
  have hSize : ‖w‖ ≤ 2 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < ‖w‖+2 by positivity)]
  have hSmooth := E.smooth.contMDiffAt
    ((isOpen_lt continuous_const continuous_norm).mem_nhds (hR.trans_lt hnR))
  let c : Ix3 → Ix3 → ℝ := fun i j => if i=j then 1 else 0
  have hBase : (∑ i : Ix3, ∑ j : Ix3, c i j * w i * w j) = ‖w‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [c,pow_two]
    · intro j _ hj
      simp [c,Ne.symm hj]
    · intro h₀
      exact (h₀ (Finset.mem_univ i)).elim
  have hComp (i : Ix3) : |w i| ≤ 2 := by
    exact (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w i : |w i| ≤ ‖w‖).trans hSize
  have hSlot (i j : Ix3) : |(endH H.g E.ι (x n) i j-c i j) * w i * w j| ≤ (ε/72)*4 := by
    rw [abs_mul,abs_mul,mul_assoc]
    exact mul_le_mul (hC (x n) hnR i j).1
      ((mul_le_mul (hComp i) (hComp j) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by norm_num))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  have hSum : |∑ i : Ix3, ∑ j : Ix3, (endH H.g E.ι (x n) i j-c i j) * w i * w j| ≤ ε/2 := by
    calc
      _ ≤ ∑ i : Ix3, ∑ j : Ix3, |(endH H.g E.ι (x n) i j-c i j) * w i * w j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Ix3, ∑ _j : Ix3, (ε/72)*4 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hSlot i j
      _ = _ := by norm_num [Fin.sum_univ_succ]; ring
  simp only [sub_mul,Finset.sum_sub_distrib,hBase] at hSum
  rw [endH_quadratic_is_actual H.g E.ι (x n) hSmooth w,hv] at hSum
  change dist ‖w‖ 1 < ε
  rw [Real.dist_eq]
  have hFact : |‖w‖-1| ≤ |1-‖w‖^2| := by
    rw [show 1-‖w‖^2 = (1-‖w‖)*(1+‖w‖) by ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+‖w‖),abs_sub_comm 1 ‖w‖]
    nlinarith [mul_nonneg (abs_nonneg (‖w‖-1)) (norm_nonneg w)]
  exact (hFact.trans hSum).trans_lt (half_lt_self hε)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_physical_unit_directions_have_euclidean_unit_limit