import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_PHYSICAL_TRANSVERSE_R2
import TOD6_HORIZON_GENERATOR_NULL_TRANSVERSE_UNIQUE
open Set Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
set_option maxHeartbeats 2000000
/-- The two coordinate derivatives of a genuine exponential disk are
not orthonormal away from the axis. Their actual nonsingular Gram
determinant, rather than fictitious orthonormality, gives uniqueness. -/
theorem other_end_actual_the_four_true_null_and_nonorthogonal_screen_slots_fix_the_transverse_vector_uniquely
    (B:ChartBilinear) (K X Y t:SpaceTimeModel) (hS:∀ u v,B u v=B v u)
    (hK:B K K=0) (hX:B K X=0) (hY:B K Y=0) (ht:B K t≠0)
    (hg:horizonScreenGramDet B X Y≠0) :
    let N:=horizonGeneratorNullNonorthogonal B K X Y t
    (B K N=1 ∧ B X N=0 ∧ B Y N=0 ∧ B N N=0) ∧
    ∀ n:SpaceTimeModel,B K n=1 → B X n=0 → B Y n=0 → B n n=0 → n=N := by
  let N:=horizonGeneratorNullNonorthogonal B K X Y t
  obtain ⟨h1,h2,h3,h4⟩:=horizon_generator_null_nonorthogonal_slots B K X Y t hS hK hX hY ht hg
  change B K N=1 at h1
  change B X N=0 at h2
  change B Y N=0 at h3
  change B N N=0 at h4
  refine ⟨⟨h1,h2,h3,h4⟩,?_⟩
  intro n hKn hXn hYn hNN
  let F:((ℝ×ℝ)×(ℝ×ℝ))→ₗ[ℝ] SpaceTimeModel :=
    { toFun := fun z => z.1.1 • K+z.1.2 • X+z.2.1 • Y+z.2.2 • N
      map_add' := by
        intro a b
        simp only [Prod.fst_add,Prod.snd_add,add_smul]
        abel
      map_smul' := by
        intro r a
        simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_smul,smul_eq_mul,RingHom.id_apply] }
  have eqs (a b c d:ℝ) : B K (F ((a,b),(c,d)))=d ∧
      B X (F ((a,b),(c,d)))=b*B X X+c*B X Y ∧
      B Y (F ((a,b),(c,d)))=b*B X Y+c*B Y Y ∧ B N (F ((a,b),(c,d)))=a := by
    dsimp only [F,LinearMap.coe_mk,AddHom.coe_mk]
    simp only [map_add,map_smul,smul_eq_mul,hK,hX,hY,h1,h2,h3,h4,
      (hS X K).trans hX,(hS Y K).trans hY,(hS N K).trans h1,(hS N X).trans h2,(hS N Y).trans h3,hS Y X,
      mul_zero,mul_one,zero_add,add_zero,and_self]
  have hbc (b c:ℝ) (hB:b*B X X+c*B X Y=0) (hC:b*B X Y+c*B Y Y=0) : b=0 ∧ c=0 := by
    have hBd : b*horizonScreenGramDet B X Y=0 := by
      unfold horizonScreenGramDet
      linear_combination (B Y Y)*hB-(B X Y)*hC
    have hCd : c*horizonScreenGramDet B X Y=0 := by
      unfold horizonScreenGramDet
      linear_combination (B X X)*hC-(B X Y)*hB
    exact ⟨(mul_eq_zero.mp hBd).resolve_right hg,(mul_eq_zero.mp hCd).resolve_right hg⟩
  have hi : Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    rintro ⟨⟨a,b⟩,c,d⟩ he
    obtain ⟨hd,hb,hc,ha⟩:=eqs a b c d
    rw [he,map_zero] at hd hb hc ha
    obtain ⟨h₁,h₂⟩:=hbc b c hb.symm hc.symm
    exact Prod.ext (Prod.ext ha.symm h₁) (Prod.ext h₂ hd.symm)
  have hf : Module.finrank ℝ ((ℝ×ℝ)×(ℝ×ℝ))=Module.finrank ℝ SpaceTimeModel := by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin]
  obtain ⟨⟨⟨a,b⟩,c,d⟩,he⟩:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=F) hf).mp hi n
  obtain ⟨hd,hb,hc,_⟩:=eqs a b c d
  rw [he,hKn] at hd
  rw [he,hXn] at hb
  rw [he,hYn] at hc
  obtain ⟨hB,hC⟩:=hbc b c hb.symm hc.symm
  change a • K+b • X+c • Y+d • N=n at he
  rw [hB,hC,←hd,zero_smul,zero_smul,one_smul,add_zero,add_zero] at he
  have hRead : B (a • K+N) (a • K+N)=0 := (congrArg (fun v:SpaceTimeModel => B v v) he).trans hNN
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,h4,h1,(hS N K).trans h1,hK,
    mul_one,mul_zero,add_zero,zero_add] at hRead
  have ha : a=0 := by linarith only [hRead]
  rw [ha,zero_smul,zero_add] at he
  exact he.symm

end
end EMClassification
#print axioms EMClassification.other_end_actual_the_four_true_null_and_nonorthogonal_screen_slots_fix_the_transverse_vector_uniquely
