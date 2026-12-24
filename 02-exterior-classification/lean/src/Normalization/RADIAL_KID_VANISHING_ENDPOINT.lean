import TOD2_NORM_RADIAL_KILLING_BOUND_R2

/-! C30R L378–386. Once the actual common L limit has been
proved zero, use the far endpoint in the same absorption, not
an additional non-vanishing hypothesis on the derivative. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option maxRecDepth 3920
set_option maxHeartbeats 1650000

theorem norm_killing_dL_bounded_by_scaled_pair {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (T : E) (L dL : F) (r α C M : ℝ) (rp:0<r) (hC:0≤C)
    (budget : ‖T‖/r+‖L‖≤M)
    (price : ‖dL‖≤C*r^(-2-α:ℝ)*‖T‖+C*r^(-1-α:ℝ)*‖L‖) :
    ‖dL‖≤C*M*r^(-1-α:ℝ) := by
  have hid : r^(-2-α:ℝ)=r^(-1-α:ℝ)/r := by
    rw [div_eq_mul_inv,←Real.rpow_neg_one,←Real.rpow_add rp]
    congr 1
    ring
  calc
    _ ≤ C*r^(-2-α:ℝ)*‖T‖+C*r^(-1-α:ℝ)*‖L‖ := price
    _ = (C*r^(-1-α:ℝ))*(‖T‖/r+‖L‖) := by rw [hid];ring
    _ ≤ (C*r^(-1-α:ℝ))*M :=
      mul_le_mul_of_nonneg_left budget (mul_nonneg hC (Real.rpow_nonneg rp.le _))
    _ = _ := by ring

theorem norm_killing_radial_first_endpoint_when_limit_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T dT : ℝ→E) (L dL : ℝ→F) (α R C : ℝ) (ha : 0<α)
    (hR : 0<R) (hC : 0≤C)
    (small : ((C^2+C)*(R^(-α)/α)+C*R^(-α))≤1/2)
    (t : ContinuousOn T (Ici R)) (dt : ContinuousOn dT (Ici R))
    (l : ContinuousOn L (Ici R)) (dl : ContinuousOn dL (Ici R))
    (eqT : ∀r,R<r→HasDerivAt T (dT r) r)
    (eqL : ∀r,R<r→HasDerivAt L (dL r) r)
    (dTPrice : ∀r≥R,‖dT r‖≤C*‖L r‖+C*r^(-1-α : ℝ)*‖T r‖)
    (dLPrice : ∀r≥R,‖dL r‖≤C*r^(-2-α : ℝ)*‖T r‖+C*r^(-1-α : ℝ)*‖L r‖)
    (hLim : Tendsto L atTop (𝓝 0)) :
    (∀r≥R,‖T r‖/r+‖L r‖≤2*(‖T R‖/R)) ∧
    ‖L R‖≤(2*C/α)*R^(-1-α:ℝ)*‖T R‖ ∧
    ‖dT R‖≤(2*C^2/α+C)*R^(-1-α:ℝ)*‖T R‖ := by
  let B := 2*(‖T R‖/R)
  have fin (U : ℝ) (h : R≤U) :
      ∀r∈Icc R U,‖T r‖/r+‖L r‖≤2*(‖T R‖/R+(1+C)*‖L U‖) := by
    have sub : Icc R U⊆Ici R := fun _ u=>u.1
    exact original_killing_finite_ray_absorbed T dT L dL α R U C ha hR h hC small
      (t.mono sub) (dt.mono sub) (l.mono sub) (dl.mono sub)
      (fun r hr=>eqT r hr.1) (fun r hr=>eqL r hr.1)
      (fun r hr=>dTPrice r hr.1) (fun r hr=>dLPrice r hr.1) U ⟨h,le_rfl⟩
  have all (r : ℝ) (hr : R≤r) : ‖T r‖/r+‖L r‖≤B := by
    have h : Tendsto (fun u:ℝ=>2*(‖T R‖/R+(1+C)*‖L u‖)) atTop (𝓝 B) := by
      simpa only [B,norm_zero,mul_zero,add_zero] using
        ((tendsto_const_nhds.add (hLim.norm.const_mul (1+C))).const_mul (2:ℝ))
    exact ge_of_tendsto h ((eventually_ge_atTop r).mono (fun U u=>fin U (hr.trans u) r ⟨hr,u⟩))
  have B0 : 0≤B := by positivity
  have diff (U : ℝ) (h : R≤U) : ‖L R-L U‖≤C*B*(R^(-α)/α) := by
    have sub : Icc R U⊆Ici R := fun _ u=>u.1
    exact original_killing_radial_skew_variation L dL α R U C B ha hR hC B0
      (l.mono sub) (dl.mono sub) (fun r hr=>eqL r hr.1)
      (fun r hr=>norm_killing_dL_bounded_by_scaled_pair (T r) (L r) (dL r)
        r α C B (hR.trans_le hr.1) hC (all r hr.1) (dLPrice r hr.1))
      R ⟨le_rfl,h⟩ U ⟨h,le_rfl⟩
  have gain : ‖L R‖≤C*B*(R^(-α)/α) := by
    have h : Tendsto (fun u=>‖L R-L u‖) atTop (𝓝 ‖L R‖) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hLim).norm
    exact le_of_tendsto h ((eventually_ge_atTop R).mono diff)
  have pow : R^(-1-α:ℝ)=R^(-α:ℝ)/R := by
    rw [div_eq_mul_inv,←Real.rpow_neg_one,←Real.rpow_add hR]
    congr 1
    ring
  have gain' : ‖L R‖≤(2*C/α)*R^(-1-α:ℝ)*‖T R‖ := by
    refine gain.trans_eq ?_
    rw [pow]
    dsimp [B]
    ring
  refine ⟨all,gain',?_⟩
  exact (dTPrice R le_rfl).trans ((add_le_add (mul_le_mul_of_nonneg_left gain' hC)
    le_rfl).trans_eq (by ring))

end
end EMClassification
#print axioms EMClassification.norm_killing_dL_bounded_by_scaled_pair
#print axioms EMClassification.norm_killing_radial_first_endpoint_when_limit_zero

