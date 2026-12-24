import TOD4_GRAPH_ACTUAL_HOLDER_STRICT_SCALAR_SECANT_R3

/-! The genuine two-point derivative defect for the Hölder graph
map. The small factor is the distance of both heights to the base
height in the same Hölder norm, not only their pointwise distances. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction ContDiff BigOperators
noncomputable section
variable {X : Type*} [MetricSpace X]

theorem actualGraphHolder_carries_same_value_bound (α : ℝ)
    (u : actualGraphHolderSubmodule X α) (x : X) : |u.val.1 x|≤‖u‖ := by
  rw [←Real.norm_eq_abs]
  exact (u.val.1.norm_coe_le_norm x).trans (le_max_left ‖u.val.1‖ ‖u.val.2‖)

set_option maxHeartbeats 1300000 in
theorem actualFilling_holder_secant_defect_uniform
    (α : ℝ) (a b u : actualGraphHolderSubmodule X α)
    (g g' : ℝ→ℝ) (D : ∀ z,HasDerivAt g (g' z) z)
    (gc : Continuous g) (gC : Continuous g')
    (M L : ℝ) (L₀ : 0≤L)
    (bound : ∀ z,|g' z|≤M)
    (lip : ∀ v w,|g' v-g' w|≤L*|v-w|) :
    let R := fun x=>actualFillingSecant g (a.val.1 x) (b.val.1 x)-g (u.val.1 x)
    let η := ‖a-u‖+‖b-u‖
    let B := ‖a‖+‖b‖+‖u‖
    (∀ x,|R x|≤M*η) ∧ (∀ x y,|R x-R y|≤(M+L*B)*η*dist x y^α) := by
  intro R η B
  let F := fun (t : ℝ) x=>b.val.1 x+t*(a.val.1 x-b.val.1 x)
  let Δ := fun t x=>F t x-u.val.1 x
  let G := fun t x=>actualFillingSecant g' (F t x) (u.val.1 x)
  let V := fun t x=>g (F t x)-g (u.val.1 x)
  have η₀ : 0≤η := add_nonneg (norm_nonneg (a-u)) (norm_nonneg (b-u))
  have cont (x : X) : Continuous (fun t=>V t x) :=
    (gc.comp (continuous_const.add (continuous_id.mul continuous_const))).sub continuous_const
  have integ (x : X) : IntervalIntegrable (fun t=>V t x) volume 0 1 := (cont x).intervalIntegrable 0 1
  have J (x : X) : R x=∫ t in (0:ℝ)..1,V t x := by
    dsimp only [R,V]
    have gI : IntervalIntegrable (fun t : ℝ=>g (F t x)) volume 0 1 :=
      (gc.comp (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    have cI : IntervalIntegrable (fun _ : ℝ=>g (u.val.1 x)) volume 0 1 := continuous_const.intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub gI cI,intervalIntegral.integral_const,sub_zero,one_smul]
    rfl
  have I (t : ℝ) (x : X) : V t x=Δ t x*G t x :=
    actualFilling_secant_recovers_value_difference g g' D gC (F t x) (u.val.1 x)
  have Q (t : ℝ) (x : X) : |G t x|≤M := actualFilling_secant_uniform_abs g' M bound _ _
  have Δ' (t : ℝ) (x : X) : Δ t x=t*(a-u).val.1 x+(1-t)*(b-u).val.1 x := by
    change b.val.1 x+t*(a.val.1 x-b.val.1 x)-u.val.1 x=
      t*(a.val.1 x-u.val.1 x)+(1-t)*(b.val.1 x-u.val.1 x)
    ring
  have difference (t A B : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      |t*A+(1-t)*B|≤|A|+|B| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ht.2)
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [ht.1]))
  have aΔ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x : X) : |Δ t x|≤η := by
    rw [Δ']
    exact (difference _ _ _ ht).trans (add_le_add
      (actualGraphHolder_carries_same_value_bound α (a-u) x)
      (actualGraphHolder_carries_same_value_bound α (b-u) x))
  have dΔ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x y : X) : |Δ t x-Δ t y|≤η*dist x y^α := by
    rw [Δ',Δ',show t*(a-u).val.1 x+(1-t)*(b-u).val.1 x-
      (t*(a-u).val.1 y+(1-t)*(b-u).val.1 y)=
        t*((a-u).val.1 x-(a-u).val.1 y)+(1-t)*((b-u).val.1 x-(b-u).val.1 y) by ring]
    exact (difference _ _ _ ht).trans ((add_le_add
      (actualGraphHolder_carries_same_holder_seminorm X α (a-u) x y)
      (actualGraphHolder_carries_same_holder_seminorm X α (b-u) x y)).trans_eq (by dsimp [η]; ring))
  have dF (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x y : X) :
      |F t x-F t y|≤(‖a‖+‖b‖)*dist x y^α := by
    rw [show F t x-F t y=t*(a.val.1 x-a.val.1 y)+(1-t)*(b.val.1 x-b.val.1 y) by dsimp [F]; ring]
    exact (difference _ _ _ ht).trans ((add_le_add
      (actualGraphHolder_carries_same_holder_seminorm X α a x y)
      (actualGraphHolder_carries_same_holder_seminorm X α b x y)).trans_eq (by ring))
  have dG (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x y : X) :
      |G t x-G t y|≤L*B*dist x y^α := by
    refine (actualFilling_secant_two_value_Lipschitz g' gC L L₀ lip _ _ _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (dF t ht x y) (actualGraphHolder_carries_same_holder_seminorm X α u x y)) L₀).trans_eq
        (by dsimp [B]; ring)
  constructor
  · intro x
    rw [J]
    have Z (t : ℝ) (ht : t∈uIoc (0:ℝ) 1) : ‖V t x‖≤M*η := by
      have H : t∈Icc (0:ℝ) 1 := by
        simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht
      rw [Real.norm_eq_abs,I,abs_mul]
      exact (mul_le_mul (aΔ t H x) (Q t x) (abs_nonneg _) η₀).trans_eq (by ring)
    simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const Z
  · intro x y
    rw [J,J,←intervalIntegral.integral_sub (integ x) (integ y)]
    have Z (t : ℝ) (ht : t∈uIoc (0:ℝ) 1) : ‖V t x-V t y‖≤(M+L*B)*η*dist x y^α := by
      have H : t∈Icc (0:ℝ) 1 := by
        simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht
      rw [Real.norm_eq_abs,I,I,show Δ t x*G t x-Δ t y*G t y=
        (Δ t x-Δ t y)*G t x+Δ t y*(G t x-G t y) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      have e := mul_le_mul (dΔ t H x y) (Q t x) (abs_nonneg _)
        (mul_nonneg η₀ (Real.rpow_nonneg dist_nonneg _))
      have f := mul_le_mul (aΔ t H y) (dG t H x y) (abs_nonneg _) η₀
      exact (add_le_add e f).trans_eq (by ring)
    simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const Z

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphHolder_carries_same_value_bound
#print axioms EMClassification.Tod4.actualFilling_holder_secant_defect_uniform
