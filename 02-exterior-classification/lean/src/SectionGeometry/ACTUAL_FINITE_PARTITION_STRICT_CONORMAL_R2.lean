import TOD4_GRAPH_ACTUAL_FILLING_MOLLIFIER_CHART_SUPPORT_R3

/-! The actual finite chart smoothing of one height preserves a
strict spacelike margin. Both the partition and the mollified
heights are physically differentiated. The original rough
height is used only by value in cancelling the cutoff terms. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualS1_same_finite_partition_conormal_expansion
    {I : Type*} (S : Finset I) (χ u : I→SpaceModel→ℝ)
    (x v : SpaceModel) (t h : ℝ)
    (pD : ∀ i∈S,DifferentiableAt ℝ (χ i) x)
    (uD : ∀ i∈S,DifferentiableAt ℝ (u i) x)
    (mass : (fun y=>∑ i∈S,χ i y)=ᶠ[𝓝 x](fun _=>(1:ℝ))) :
    t-fderiv ℝ (fun y=>∑ i∈S,χ i y*u i y) x v=
      (∑ i∈S,χ i x*(t-fderiv ℝ (u i) x v)) -
      (∑ i∈S,fderiv ℝ (χ i) x v*(u i x-h)) := by
  have z : (∑ i∈S,fderiv ℝ (χ i) x v)=0 := by
    rw [←_root_.sum_apply,←fderiv_fun_sum pD,mass.fderiv_eq,
      (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).fderiv]
    rfl
  have M : (∑ i∈S,χ i x)=1 := mass.eq_of_nhds
  have D (i : I) (H : i∈S) :
      fderiv ℝ (fun y=>χ i y*u i y) x v =
        χ i x*fderiv ℝ (u i) x v+u i x*fderiv ℝ (χ i) x v := by
    have R := ((pD i H).hasFDerivAt.mul (uD i H).hasFDerivAt).fderiv
    change fderiv ℝ (fun y=>χ i y*u i y) x=_ at R
    rw [R,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
  have Dsum (i : I) (H : i∈S) : DifferentiableAt ℝ (fun y=>χ i y*u i y) x :=
    (pD i H).mul (uD i H)
  rw [fderiv_fun_sum Dsum,_root_.sum_apply]
  rw [show (∑ i∈S,(fderiv ℝ (fun y=>χ i y*u i y) x) v)=
      ∑ i∈S,(χ i x*fderiv ℝ (u i) x v+u i x*fderiv ℝ (χ i) x v)
    from Finset.sum_congr rfl D]
  simp only [Finset.sum_add_distrib,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,M,one_mul,z,zero_mul,sub_zero]
  have E : (∑ i∈S,u i x*fderiv ℝ (χ i) x v)=(∑ i∈S,fderiv ℝ (χ i) x v*u i x) :=
    Finset.sum_congr rfl (fun i _=>mul_comm _ _)
  rw [E]
  ring

theorem actualS1_same_finite_smooth_atlas_preserves_uniform_conormal_margin
    {I : Type*} (S : Finset I) (χ u : I→SpaceModel→ℝ)
    (x v : SpaceModel) (t h c δ K : ℝ)
    (pD : ∀ i∈S,DifferentiableAt ℝ (χ i) x)
    (uD : ∀ i∈S,DifferentiableAt ℝ (u i) x)
    (mass : (fun y=>∑ i∈S,χ i y)=ᶠ[𝓝 x](fun _=>(1:ℝ)))
    (pos : ∀ i∈S,0≤χ i x)
    (margin : ∀ i∈S,c≤t-fderiv ℝ (u i) x v)
    (err : ∀ i∈S,|u i x-h|≤δ) (δ₀ : 0≤δ)
    (pBound : (∑ i∈S,|fderiv ℝ (χ i) x v|)≤K) :
    c-δ*K≤t-fderiv ℝ (fun y=>∑ i∈S,χ i y*u i y) x v := by
  rw [actualS1_same_finite_partition_conormal_expansion S χ u x v t h pD uD mass]
  have M : (∑ i∈S,χ i x)=1 := mass.eq_of_nhds
  have A : c≤∑ i∈S,χ i x*(t-fderiv ℝ (u i) x v) := by
    rw [show c=(∑ i∈S,χ i x*c) by rw [←Finset.sum_mul,M,one_mul]]
    exact Finset.sum_le_sum (fun i H=>mul_le_mul_of_nonneg_left (margin i H) (pos i H))
  have B : (∑ i∈S,fderiv ℝ (χ i) x v*(u i x-h))≤δ*K := by
    calc
      _ ≤ ∑ i∈S,(|fderiv ℝ (χ i) x v|) * δ := by
        apply Finset.sum_le_sum
        intro i H
        exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (err i H) (abs_nonneg _))
      _ = δ*(∑ i∈S,|fderiv ℝ (χ i) x v|) := by rw [←Finset.sum_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left pBound δ₀
  exact sub_le_sub A B

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_same_finite_partition_conormal_expansion
#print axioms EMClassification.Tod4.actualS1_same_finite_smooth_atlas_preserves_uniform_conormal_margin
