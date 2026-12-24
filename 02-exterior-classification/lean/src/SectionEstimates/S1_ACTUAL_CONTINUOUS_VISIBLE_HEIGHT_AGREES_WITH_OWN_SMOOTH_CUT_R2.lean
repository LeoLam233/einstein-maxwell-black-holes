import Mathlib.Analysis.Calculus.ImplicitContDiff

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The continuous height actually chosen by the two old sides is
the smooth implicit solution of its own physical cut equation. A
different local solution is never substituted for this height. -/
theorem actualS1_same_continuous_height_is_smooth_from_its_true_defining_scalar
    (A : (ℝ × E)→L[ℝ]V) (z : V) (f : E→ℝ) (x : E) (d : V→ℝ)
    (c : ContinuousAt f x) (D : ContDiffAt ℝ ∞ d (z+A (f x,x)))
    (pos : 0<fderiv ℝ d (z+A (f x,x)) (A (1,0)))
    (zero : ∀ᶠ y in 𝓝 x,d (z+A (f y,y))=0) :
    ContDiffAt ℝ ∞ f x := by
  let q : E×ℝ := (x,f x)
  let R : (E×ℝ)≃L[ℝ](ℝ×E) := ContinuousLinearEquiv.prodComm ℝ E ℝ
  let L := A.comp R.toContinuousLinearMap
  let T := fun y=>z+L y
  let g := d∘T
  have Tg : T q=z+A (f x,x) := rfl
  have TS : ContDiffAt ℝ ∞ T q := contDiffAt_const.add L.contDiff.contDiffAt
  have gS : ContDiffAt ℝ ∞ g q := (Tg.symm ▸ D).comp q TS
  have gz : g q=0 := zero.self_of_nhds
  have td : HasFDerivAt T L q := L.hasFDerivAt.const_add z
  have gd := ((Tg.symm ▸ D).differentiableAt (by simp)).hasFDerivAt.comp q td
  let C := fderiv ℝ g q (0,1)
  have Cpos : 0<C := by
    unfold C
    rw [gd.fderiv,ContinuousLinearMap.comp_apply,Tg]
    exact pos
  let P := (fderiv ℝ g q).comp (ContinuousLinearMap.inr ℝ E ℝ)
  have Pr : P=C • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro t
    change fderiv ℝ g q (0,t)=C*t
    rw [show ((0,t):E×ℝ)=t • ((0,1):E×ℝ) by simp,map_smul,smul_eq_mul]
    exact mul_comm _ _
  let J : ℝ→L[ℝ]ℝ := C⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let K : ℝ≃L[ℝ]ℝ := ContinuousLinearEquiv.equivOfInverse
    (C • ContinuousLinearMap.id ℝ ℝ) J
    (fun t=>by change C⁻¹*(C*t)=t; field_simp [Cpos.ne'])
    (fun t=>by change C*(C⁻¹*t)=t; field_simp [Cpos.ne'])
  have Pinv : P.IsInvertible := by rw [Pr]; exact ⟨K,rfl⟩
  let b := gS.implicitFunction (by decide) Pinv
  have bS : ContDiffAt ℝ ∞ b x := gS.contDiffAt_implicitFunction _ _
  have ev : ∀ᶠ y : E×ℝ in 𝓝 q,g y=g q↔b y.1=y.2 :=
    gS.eventually_apply_eq_iff_implicitFunction _ _
  have map : Tendsto (fun y=>(y,f y)) (𝓝 x) (𝓝 q) :=
    (continuousAt_id.prodMk c).tendsto
  apply bS.congr_of_eventuallyEq
  filter_upwards [map.eventually ev,zero] with y H Z
  symm
  apply H.mp
  rw [gz]
  exact Z

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_continuous_height_is_smooth_from_its_true_defining_scalar
