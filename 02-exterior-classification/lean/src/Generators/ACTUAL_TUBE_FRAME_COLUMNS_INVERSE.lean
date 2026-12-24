import GEODESIC_ACTUAL_RICCI_SCREEN_R2

open Set Function
namespace EMClassification
noncomputable section
theorem LightScreen.actual_tube_jacobian_columns_equiv
    {B : ChartBilinear} {k X Y : SpaceTimeModel} (h : LightScreen B k X Y)
    (hs : ∀ u v, B u v = B v u) (hk : B k k = 0)
    {n : SpaceTimeModel} (h1 : B k n = 1) (h2 : B X n = 0) (h3 : B Y n = 0) :
    ∃ A : ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] SpaceTimeModel,
      ∀ a : (ℝ × ℝ) × (ℝ × ℝ), A a =
        a.1.1 • k + a.1.2 • X + a.2.1 • Y + a.2.2 • n := by
  let F : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] SpaceTimeModel :=
    { toFun := fun a => a.1.1 • k + a.1.2 • X + a.2.1 • Y + a.2.2 • n
      map_add' := by
        intro a b
        simp only [Prod.fst_add,Prod.snd_add,add_smul]
        abel
      map_smul' := by
        intro r a
        simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_smul,smul_eq_mul,RingHom.id_apply] }
  have hX := (hs X k).trans h.kX
  have hY := (hs Y k).trans h.kY
  have hN := (hs n k).trans h1
  have hNX := (hs n X).trans h2
  have hNY := (hs n Y).trans h3
  have hYX := (hs Y X).trans h.XY
  have coef (a b c d : ℝ) :
      B k (F ((a,b),(c,d))) = d ∧ B X (F ((a,b),(c,d))) = b ∧
      B Y (F ((a,b),(c,d))) = c ∧ B n (F ((a,b),(c,d))) = a + d * B n n := by
    change let z := a • k + b • X + c • Y + d • n; B k z = d ∧ B X z = b ∧ B Y z = c ∧ B n z = a + d * B n n
    simp only [map_add,map_smul,smul_eq_mul,h.kX,h.kY,h.XX,h.YY,h.XY,hX,hY,hN,hNX,hNY,
      hYX,h1,h2,h3,hk,mul_zero,mul_one,zero_add,add_zero,and_self]
  have hi : Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    rintro ⟨⟨a,b⟩,c,d⟩ he
    obtain ⟨hd,hb,hc,ha⟩ := coef a b c d
    rw [he,map_zero] at hd hb hc ha
    rw [← hd,zero_mul,add_zero] at ha
    exact Prod.ext (Prod.ext ha.symm hb.symm) (Prod.ext hc.symm hd.symm)
  have hf : Module.finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ)) = Module.finrank ℝ SpaceTimeModel := by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin]
  have hS := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=F) hf).mp hi
  let A := (LinearEquiv.ofBijective F ⟨hi,hS⟩).toContinuousLinearEquiv
  exact ⟨A,fun _ => rfl⟩
end
end EMClassification
#print axioms EMClassification.LightScreen.actual_tube_jacobian_columns_equiv