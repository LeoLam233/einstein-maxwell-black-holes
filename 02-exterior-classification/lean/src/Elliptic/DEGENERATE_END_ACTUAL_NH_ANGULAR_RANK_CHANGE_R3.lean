import MODEL_FOUNDATION_R3
import Mathlib.Tactic.FieldSimp

/-! Equation (angularmetric) uses the same true limiting horizon
metric and original generator. The transformation preserves the
orthogonal directions, shrinks Y by exactly q⁻², and gives true
positive bounds even where the angular rotation vanishes. -/
namespace EMClassification.Tod4
open Set Function ContinuousLinearMap
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualNHAngularRankChange
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (Y : E) (ℓ : ℝ) (u v : E) : ℝ :=
  let c := γ Y Y
  let q := 1+ℓ*c
  γ u v - (ℓ*(2+ℓ*c)/q^2) * γ Y u * γ Y v

theorem actualNH_angular_same_rank_reads_generator
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (Y v : E) (ℓ : ℝ) (Q : 1+ℓ*γ Y Y≠0) :
    actualNHAngularRankChange γ Y ℓ Y v=(γ Y v)/(1+ℓ*γ Y Y)^2 := by
  unfold actualNHAngularRankChange
  field_simp [Q]
  ring

theorem actualNH_angular_same_rank_keeps_orthogonal_vectors
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (Y u v : E) (ℓ : ℝ) (orth : γ Y u=0) :
    actualNHAngularRankChange γ Y ℓ u v=γ u v := by
  simp [actualNHAngularRankChange,orth]

theorem actualNH_true_angular_Cauchy_Schwarz_for_same_metric
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (Y v : E)
    (sym : ∀ u w,γ u w=γ w u) (pos : ∀ u,u≠0→0<γ u u) :
    (γ Y v)^2≤γ Y Y*γ v v := by
  by_cases hY : Y=0
  · rw [hY,map_zero]
    simp
  let c := γ Y Y
  let p := γ Y v
  let u := v-(p/c) • Y
  have C : 0<c := pos Y hY
  have U : 0≤γ u u := by
    by_cases h:u=0
    · simp [h]
    · exact (pos u h).le
  have calcU : γ u u=γ v v-p^2/c := by
    unfold u
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
    rw [sym v Y]
    change γ v v-p/c*p-p/c*(p-p/c*c)=γ v v-p^2/c
    field_simp [C.ne']
    ring
  rw [calcU] at U
  have H := (div_le_iff₀ C).1 (le_of_sub_nonneg U)
  exact H.trans_eq (mul_comm _ _)

theorem actualNH_true_angular_rank_positive_in_all_same_directions
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (Y v : E) (ℓ : ℝ) (L : 0≤ℓ)
    (sym : ∀ u w,γ u w=γ w u) (pos : ∀ u,u≠0→0<γ u u) :
    γ v v/(1+ℓ*γ Y Y)^2≤actualNHAngularRankChange γ Y ℓ v v ∧
      actualNHAngularRankChange γ Y ℓ v v≤γ v v := by
  let c := γ Y Y
  let q := 1+ℓ*c
  let k := ℓ*(2+ℓ*c)/q^2
  have C : 0≤c := by
    by_cases h:Y=0
    · simp only [c,h,map_zero,le_refl]
    · exact (pos Y h).le
  have Q : 0<q := by dsimp only [q];positivity
  have K : 0≤k := by dsimp only [k];positivity
  have Kq : 1-k*c=1/q^2 := by dsimp [k,q];field_simp [show 1+ℓ*c≠0 from Q.ne'];ring
  have B := actualNH_true_angular_Cauchy_Schwarz_for_same_metric γ Y v sym pos
  change γ v v/q^2≤γ v v-k*γ Y v*γ Y v ∧ γ v v-k*γ Y v*γ Y v≤γ v v
  refine ⟨?_,?_⟩
  · calc
      _ = (1-k*c)*γ v v := by rw [Kq];ring
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_left B K
        nlinarith only [H]
  · have H := mul_nonneg K (sq_nonneg (γ Y v))
    nlinarith only [H]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_angular_same_rank_reads_generator
#print axioms EMClassification.Tod4.actualNH_true_angular_Cauchy_Schwarz_for_same_metric
#print axioms EMClassification.Tod4.actualNH_true_angular_rank_positive_in_all_same_directions
