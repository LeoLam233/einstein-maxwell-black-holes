import TOD4_SCHAUDER_ACTUAL_INTERPOLATION_HOLDER_R2

/-! Radius-weighted absorption with the real interior
buffer. Every local image may be taken within half the
distance to the original boundary, so no global lapse
or Hessian bound enters the final constant. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_distance_to_ball_boundary_comparable
    (z x y : SpaceModel) (R : ℝ) (hx : x∈ball z R)
    (hy : y∈ball x ((R-dist x z)/2)) :
    y∈ball z R ∧ (R-dist x z)/2≤ R-dist y z := by
  have h₀ : 0<R-dist x z := sub_pos.mpr (mem_ball.mp hx)
  have h := dist_triangle y x z
  have b := mem_ball.mp hy
  exact ⟨mem_ball.mpr (by linarith only [h,h₀,b]),by linarith only [h,b]⟩

theorem actualGraph_interior_weighted_hessian_absorption
    (z : SpaceModel) (R ε δ A : ℝ) (R₀ : 0<R) (ε₀ : 0<ε)
    (_δ₀ : 0≤δ) (δ₁ : 4*δ<1) (H : SpaceModel→ℝ)
    (H₀ : ∀ x∈ball z R,0≤H x)
    (HB : ∃ B≥0,∀ x∈ball z R,H x≤B)
    (loc : ∀ x∈ball z R,∀ m≥0,
      (∀ y∈ball x ((R-dist x z)/2),H y≤m) →
      (ε*(R-dist x z))^2*H x≤A+δ*(ε*(R-dist x z))^2*m) :
    ∀ x∈ball z R,(ε*(R-dist x z))^2*H x≤ A/(1-4*δ) := by
  let U := ball z R
  let ρ := fun x : SpaceModel=>ε*(R-dist x z)
  let F := fun x=>ρ x^2*H x
  let V := F '' U
  have zU : z∈U := mem_ball_self R₀
  have nV : V.Nonempty := ⟨F z,mem_image_of_mem F zU⟩
  have rpos (x : SpaceModel) (hx : x∈U) : 0<ρ x :=
    mul_pos ε₀ (sub_pos.mpr (mem_ball.mp hx))
  obtain ⟨B,B₀,HB⟩ := HB
  have bV : BddAbove V := by
    refine ⟨(ε*R)^2*B,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have h : ρ x≤ε*R := mul_le_mul_of_nonneg_left (sub_le_self _ dist_nonneg) ε₀.le
    have q : ρ x^2≤(ε*R)^2 := pow_le_pow_left₀ (rpos x hx).le h _
    exact mul_le_mul q (HB x hx) (H₀ x hx) (sq_nonneg _)
  let S := sSup V
  have Hle (x : SpaceModel) (hx : x∈U) : F x≤S := le_csSup bV (mem_image_of_mem F hx)
  have S₀ : 0≤S := (mul_nonneg (sq_nonneg (ρ z)) (H₀ z zU)).trans (Hle z zU)
  have Fmax (x : SpaceModel) (hx : x∈U) : F x≤A+4*δ*S := by
    let m := 4*S/(ρ x)^2
    have m₀ : 0≤m := div_nonneg (by positivity) (sq_nonneg _)
    have M (y : SpaceModel) (hy : y∈ball x ((R-dist x z)/2)) : H y≤m := by
      obtain ⟨hyU,w⟩ := actualGraph_distance_to_ball_boundary_comparable z x y R hx hy
      have w' : ρ x≤2*ρ y := by
        dsimp only [ρ]
        have h := mul_le_mul_of_nonneg_left w ε₀.le
        linarith only [h]
      have k : ρ x^2≤4*ρ y^2 := by
        have h := pow_le_pow_left₀ (rpos x hx).le w' 2
        nlinarith only [h]
      apply (le_div_iff₀ (sq_pos_of_pos (rpos x hx))).mpr
      calc
        _ = ρ x^2*H y := by ring
        _ ≤ 4*ρ y^2*H y := mul_le_mul_of_nonneg_right k (H₀ y hyU)
        _ = 4*F y := by unfold F; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Hle y hyU) (by norm_num)
    have e : ρ x^2*m=4*S := by
      dsimp only [m]
      field_simp [(rpos x hx).ne']
    have T := loc x hx m m₀ M
    change F x≤A+δ*ρ x^2*m at T
    rw [mul_assoc,e] at T
    (convert T using 1; ring)
  have Smax : S≤A+4*δ*S := by
    apply csSup_le nV
    rintro _ ⟨x,hx,rfl⟩
    exact Fmax x hx
  have Sp : S≤ A/(1-4*δ) := by
    apply (le_div_iff₀ (sub_pos.mpr δ₁)).mpr
    nlinarith only [Smax]
  intro x hx
  exact (Hle x hx).trans Sp

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_distance_to_ball_boundary_comparable
#print axioms EMClassification.Tod4.actualGraph_interior_weighted_hessian_absorption
