import TOD4_S1_ACTUAL_FINITE_PARTITION_STRICT_CONORMAL_R2

open Set Filter Function MeasureTheory Metric TopologicalSpace
open scoped Topology ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- A piece is evaluated only where its actual partition weight is
supported. Thus separate physical chart smoothers can be glued
without postulating smoothness outside their own chart. -/
theorem actualS1_supported_written_smoother_product_has_true_global_smoothness
    (χ u : SpaceModel→ℝ) (O : Set SpaceModel) (Oo : IsOpen O)
    (χS : ContDiff ℝ ∞ χ) (uS : ContDiffOn ℝ ∞ u O) (S : tsupport χ⊆O) :
    ContDiff ℝ ∞ (fun x=>χ x*u x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases X : x∈tsupport χ
  · exact χS.contDiffAt.mul (uS.contDiffAt (Oo.mem_nhds (S X)))
  · have E : (fun y=>χ y*u y)=ᶠ[𝓝 x](fun _=>(0:ℝ)) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.eventually_mem X] with y Y
      rw [notMem_support.mp (fun h=>Y (subset_tsupport _ h)),zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq E

theorem actualS1_supported_written_smoother_product_true_jet
    (χ u : SpaceModel→ℝ) (O : Set SpaceModel) (Oo : IsOpen O)
    (x v : SpaceModel) (χS : ContDiff ℝ ∞ χ) (uS : ContDiffOn ℝ ∞ u O) (S : tsupport χ⊆O) :
    fderiv ℝ (fun y=>χ y*u y) x v=χ x*fderiv ℝ u x v+fderiv ℝ χ x v*u x := by
  by_cases X : x∈tsupport χ
  · have D := (χS.contDiffAt (x:=x)).differentiableAt (by simp : (∞:ℕ∞ω)≠0)
    have E := (uS.contDiffAt (Oo.mem_nhds (S X))).differentiableAt (by simp : (∞:ℕ∞ω)≠0)
    have J := (D.hasFDerivAt.mul E.hasFDerivAt).fderiv
    change fderiv ℝ (fun y=>χ y*u y) x=_ at J
    rw [J]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    ring
  · have E : χ=ᶠ[𝓝 x](fun _=>(0:ℝ)) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.eventually_mem X] with y Y
      exact notMem_support.mp (fun h=>Y (subset_tsupport _ h))
    have F : (fun y=>χ y*u y)=ᶠ[𝓝 x](fun _=>(0:ℝ)) :=
      E.mono (fun y Y=>by change χ y*u y=0; rw [show χ y=0 from Y,zero_mul])
    have J := (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv
    rw [F.fderiv_eq,E.fderiv_eq,J,zero_apply,E.eq_of_nhds]
    ring

/-- The actual partition smoother preserves a strict conormal
margin using only the chart-local margin at nonzero weights and
height error on the closed supports. This is the form needed when
patching inward mollification next to corners and interior charts. -/
theorem actualS1_supported_finite_smoothing_preserves_same_uniform_conormal
    {I : Type*} (N : Finset I) (χ u : I→SpaceModel→ℝ) (O : I→Set SpaceModel)
    (Oo : ∀ i∈N,IsOpen (O i))
    (χS : ∀ i∈N,ContDiff ℝ ∞ (χ i)) (uS : ∀ i∈N,ContDiffOn ℝ ∞ (u i) (O i))
    (sup : ∀ i∈N,tsupport (χ i)⊆O i)
    (x v : SpaceModel) (t h c δ K : ℝ) (δ0 : 0≤δ)
    (mass : (fun y=>∑ i∈N,χ i y)=ᶠ[𝓝 x](fun _=>(1:ℝ)))
    (nonneg : ∀ i∈N,0≤χ i x)
    (margin : ∀ i∈N,0<χ i x→c≤t-fderiv ℝ (u i) x v)
    (err : ∀ i∈N,x∈tsupport (χ i)→|u i x-h|≤δ)
    (pBound : (∑ i∈N,|fderiv ℝ (χ i) x v|)≤K) :
    let w := fun y=>∑ i∈N,χ i y*u i y
    ContDiff ℝ ∞ w ∧ c-δ*K≤t-fderiv ℝ w x v := by
  classical
  intro w
  have CS (i : I) (I : i∈N) : ContDiff ℝ ∞ (fun y=>χ i y*u i y) :=
    actualS1_supported_written_smoother_product_has_true_global_smoothness (χ i) (u i) (O i)
      (Oo i I) (χS i I) (uS i I) (sup i I)
  have WS : ContDiff ℝ ∞ w := by
    unfold w
    exact ContDiff.sum CS
  refine ⟨WS,?_⟩
  have χD (i : I) (I : i∈N) : DifferentiableAt ℝ (χ i) x :=
    (χS i I).contDiffAt.differentiableAt (by simp)
  have Z : (∑ i∈N,fderiv ℝ (χ i) x v)=0 := by
    rw [←_root_.sum_apply,←fderiv_fun_sum χD,mass.fderiv_eq,
      (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).fderiv]
    rfl
  have M : (∑ i∈N,χ i x)=1 := mass.eq_of_nhds
  have J : fderiv ℝ w x v=∑ i∈N,(χ i x*fderiv ℝ (u i) x v+fderiv ℝ (χ i) x v*u i x) := by
    unfold w
    have E (i : I) (I : i∈N) : DifferentiableAt ℝ (fun y=>χ i y*u i y) x :=
      (CS i I).contDiffAt.differentiableAt (by simp)
    rw [fderiv_fun_sum E,_root_.sum_apply]
    exact Finset.sum_congr rfl (fun i I=>actualS1_supported_written_smoother_product_true_jet
      (χ i) (u i) (O i) (Oo i I) x v (χS i I) (uS i I) (sup i I))
  have A : c≤∑ i∈N,χ i x*(t-fderiv ℝ (u i) x v) := by
    rw [show c=(∑ i∈N,χ i x*c) by rw [←Finset.sum_mul,M,one_mul]]
    apply Finset.sum_le_sum
    intro i I
    rcases lt_or_eq_of_le (nonneg i I) with C|C
    · exact mul_le_mul_of_nonneg_left (margin i I C) C.le
    · rw [←C,zero_mul,zero_mul]
  have B : (∑ i∈N,fderiv ℝ (χ i) x v*(u i x-h))≤δ*K := by
    calc
      _≤∑ i∈N,(|fderiv ℝ (χ i) x v|) * δ := by
        apply Finset.sum_le_sum
        intro i I
        by_cases X : x∈tsupport (χ i)
        · exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (err i I X) (abs_nonneg _))
        · have E : χ i=ᶠ[𝓝 x](fun _=>(0:ℝ)) := by
            filter_upwards [(isClosed_tsupport (χ i)).isOpen_compl.eventually_mem X] with y Y
            exact notMem_support.mp (fun h=>Y (subset_tsupport _ h))
          rw [E.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv,zero_apply,
            abs_zero,zero_mul]
          simp
      _ = δ*(∑ i∈N,|fderiv ℝ (χ i) x v|) := by rw [←Finset.sum_mul,mul_comm]
      _≤_ := mul_le_mul_of_nonneg_left pBound δ0
  have X : t-fderiv ℝ w x v=
      (∑ i∈N,χ i x*(t-fderiv ℝ (u i) x v))-(∑ i∈N,fderiv ℝ (χ i) x v*(u i x-h)) := by
    simp_rw [J,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,M,Z,one_mul,zero_mul]
    ring
  rw [X]
  linarith only [A,B]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_supported_written_smoother_product_has_true_global_smoothness
#print axioms EMClassification.Tod4.actualS1_supported_written_smoother_product_true_jet
#print axioms EMClassification.Tod4.actualS1_supported_finite_smoothing_preserves_same_uniform_conormal
