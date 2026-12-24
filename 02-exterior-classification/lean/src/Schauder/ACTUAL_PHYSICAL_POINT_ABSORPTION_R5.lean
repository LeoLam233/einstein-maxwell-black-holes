import TOD4_SCHAUDER_ACTUAL_CENTER_SMOOTH_AFFINE_DATA_R4
import TOD4_SCHAUDER_ACTUAL_NORMALIZED_SMOOTH_ABSORBED_R2

/-! The actual center estimate on a common physical buffer.
The inverse Cholesky frame and the forward Hessian scale are
both paid before choosing the small interpolation parameter.
The small coefficient now multiplies r² times the *original*
physical Hessian bound, rather than the normalized one. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

set_option maxHeartbeats 1450000 in
theorem actualGraph_same_physical_center_absorbs_original_Hessian
    (α B ML MK δ : ℝ) (α₀ : 0<α) (α₁ : α<1)
    (B₀ : 0≤B) (ML₀ : 0≤ML) (MK₀ : 0≤MK) (δ₀ : 0<δ) :
    ∃ D≥0,∃ C≥0,∃ χ : SpaceModel→ℝ,
      (∀ x∉closedBall (0:SpaceModel) 2,χ x=0) ∧
      (∃ L≥0,actualNewtonScalarHolderBound α L χ) ∧
      ∀ (u f : SpaceModel→ℝ) (A : SpaceModel→Matrix Ix3 Ix3 ℝ)
        (O : Opens SpaceModel) (z : SpaceModel) (r U H S e : ℝ)
        (_r₀ : 0<r) (_U₀ : 0≤U) (_H₀ : 0≤H) (_S₀ : 0≤S) (_e₀ : 0≤e)
        (_small₁ : 18*D*e≤1/2) (_small₂ : 9*e^2<1)
        (L : SpaceModel→L[ℝ]SpaceModel) (P : Matrix Ix3 Ix3 ℝ),
        (show Matrix Ix3 Ix3 ℝ from fun i j=>L (endUnitAxis j) i)*P.transpose=1 →
        (∀ i j,|L (endUnitAxis j) i|≤ML) →
        (∀ i j,|P.transpose i j|≤MK) →
        let a := fun x=>z+r • L x
        let Q := actualGraphNormalizedCoefficient A P L z r
        MapsTo a (ball (0:SpaceModel) 3) O →
        ContDiffOn ℝ 2 u O →
        (∀ x∈O,|u x|≤U) →
        (∀ x∈O,∀ i j,|graphCoreHessian u x i j|≤H) →
        ActualGraphLocalScalarHolderBound O α S f →
        (∀ x∈O,∀ i j,A x i j=A x j i) →
        (∀ x∈O,actualNewtonMatrixContraction A (graphCoreHessian u) x=f x) →
        (∀ i j,ActualGraphLocalScalarHolderBound (ball (0:SpaceModel) 2) α B (fun x=>Q x i j)) →
        actualNewtonHolderMatrixBound α e (actualGraphCutSchauderB χ Q) →
        ∀ i j,r^2*|graphCoreHessian u z i j|≤
          C*(U+r^2*(S*(1+(r*‖L‖)^α)))+δ*r^2*H := by
  let c := 81*MK^2*ML^2
  have c₀ : 0≤c := by dsimp [c]; positivity
  let δ' := δ/(1+c)
  have pp : 0<1+c := by positivity
  have δ'p : 0<δ' := div_pos δ₀ pp
  have price : c*δ'≤δ := by
    unfold δ'
    calc
      _ ≤ (1+c)*(δ/(1+c)) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (div_nonneg δ₀.le pp.le)
      _ = _ := by field_simp [pp.ne']
  obtain ⟨D,D₀,C,C₀,η,χ,_ηg,χs,χH,solve⟩ :=
    actualGraph_normalized_genuine_smooth_Schauder_absorbs_Hessian α B δ' α₀ α₁ B₀ δ'p
  refine ⟨D,D₀,9*MK^2*C,by positivity,χ,χs,χH,?_⟩
  intro u f A O z r U H S e r₀ U₀ H₀ S₀ e₀ small₁ small₂ L P pk pL pP a Q fit
    uc hu hH sf sym eq BH cut i j
  let G := r^2*(S*(1+(r*‖L‖)^α))
  let K := 9*ML^2*r^2*H
  obtain ⟨U_c,U_u,U_H,gH,qs,eqQ⟩ := actualGraph_center_original_smooth_normalized_data u f A O z r α U H S ML
    r₀ α₀.le H₀ S₀ ML₀ L P pk pL fit uc hu hH sf sym eq
  have G₀ : 0≤G := by dsimp [G]; positivity
  have K₀ : 0≤K := by dsimp [K]; positivity
  obtain ⟨_,_,hq⟩ := solve (u∘a) (fun x=>r^2*f (a x)) Q U G K e U₀ G₀ K₀ e₀ small₁ small₂
    U_c U_u U_H gH BH qs eqQ cut
  have az : a 0=z := by dsimp [a]; rw [map_zero,smul_zero,add_zero]
  have pO : z∈O := az ▸ fit (mem_ball_self (by norm_num : (0:ℝ)<3))
  have eH := actualGraph_classical_hessian_physical_scale u O uc z L (0:SpaceModel) r
    (show a 0∈O from fit (mem_ball_self (by norm_num : (0:ℝ)<3)))
  change (show Matrix Ix3 Ix3 ℝ from graphCoreHessian (u∘a) 0)=
    r^2 • ((show Matrix Ix3 Ix3 ℝ from fun i j=>L (endUnitAxis j) i).transpose*
      (show Matrix Ix3 Ix3 ℝ from graphCoreHessian u (a 0))*
      (show Matrix Ix3 Ix3 ℝ from fun i j=>L (endUnitAxis j) i)) at eH
  rw [az] at eH
  have Wp : 0≤C*(G+U)+δ'*K := by positivity
  have pH := (actualGraph_same_affine_scaled_Hessian_prices r ML MK H (C*(G+U)+δ'*K) r₀ ML₀ MK₀ H₀ Wp
    (fun i j=>L (endUnitAxis j) i) P.transpose (graphCoreHessian u z) (graphCoreHessian (u∘a) 0)
    pk pL pP (hH z pO) hq eH).2 i j
  have eV : 9*MK^2*(C*(G+U)+δ'*K)=(9*MK^2*C)*(U+G)+(c*δ')*r^2*H := by
    dsimp [K,c]
    ring
  rw [eV] at pH
  exact pH.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right price (sq_nonneg r)) H₀) _)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_physical_center_absorbs_original_Hessian
