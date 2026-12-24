import TOD4_STATIONARY_CORE_ACTUAL_AVERAGE_UNIT_GENERATOR

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Extending the original compact-tube average by affine
stationary time leaves its full differential unchanged at
the same genuine base section.  The transverse differential
comes from the restriction; the time derivative is exactly
the original normalized generator slot. -/
theorem actualStationary_extend_affinely_preserves_actual_section_jet
    (f : ℝ×SpaceModel→ℝ) (y : SpaceModel)
    (Df : HasFDerivAt f (fderiv ℝ f (0,y)) (0,y))
    (T : (fderiv ℝ f (0,y)) (1,0)=1) :
    let τ : ℝ×SpaceModel→ℝ := fun x=>x.1+f (0,x.2)
    HasFDerivAt τ (fderiv ℝ f (0,y)) (0,y) := by
  intro τ
  let B : (ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel) :=
    (ContinuousLinearMap.inr ℝ ℝ SpaceModel).comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
  let A : (ℝ×SpaceModel)→L[ℝ]ℝ := ContinuousLinearMap.fst ℝ ℝ SpaceModel
  have hB : HasFDerivAt (fun x : ℝ×SpaceModel=>(0,x.2)) B (0,y) := B.hasFDerivAt
  have hA : HasFDerivAt (fun x : ℝ×SpaceModel=>x.1) A (0,y) := A.hasFDerivAt
  have h := hA.add (Df.comp (0,y) hB)
  have E : A+(fderiv ℝ f (0,y)).comp B=fderiv ℝ f (0,y) := by
    apply ContinuousLinearMap.ext
    intro x
    change x.1+(fderiv ℝ f (0,y)) (0,x.2)=(fderiv ℝ f (0,y)) x
    have F : x=x.1 • ((1,0):ℝ×SpaceModel)+(0,x.2) := by ext <;> simp
    have H := congrArg (fderiv ℝ f (0,y)) F
    rw [map_add,map_smul,T,smul_eq_mul,mul_one] at H
    exact H.symm
  exact E ▸ h

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualStationary_extend_affinely_preserves_actual_section_jet