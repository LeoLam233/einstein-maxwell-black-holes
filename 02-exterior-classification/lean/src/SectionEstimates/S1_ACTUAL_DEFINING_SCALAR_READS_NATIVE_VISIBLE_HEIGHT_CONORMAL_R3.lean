import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A genuine physical defining scalar that vanishes on the same
written height gives exactly that height's conormal. The coefficient
is its own derivative along the retained vertical, so a vertical
future test fixes the sign without another choice of conormal. -/
theorem actualS1_same_physical_defining_scalar_reads_exact_height_conormal
    (A : (ℝ × E)→L[ℝ]V) (z : V) (f : E→ℝ) (x : E) (d : V→ℝ)
    (h : DifferentiableAt ℝ f x) (D : DifferentiableAt ℝ d (z+A (f x,x)))
    (zero : ∀ᶠ y in 𝓝 x,d (z+A (f y,y))=0) :
    ∀ v : ℝ × E, fderiv ℝ d (z+A (f x,x)) (A v)=
      fderiv ℝ d (z+A (f x,x)) (A (1,0))*(v.1-fderiv ℝ f x v.2) := by
  let g := fun y=>z+A (f y,y)
  let T := (fderiv ℝ f x).prod (ContinuousLinearMap.id ℝ E)
  let P := fderiv ℝ d (g x)
  have hT : HasFDerivAt (fun y=>(f y,y)) T x := h.hasFDerivAt.prodMk (hasFDerivAt_id x)
  have dg : HasFDerivAt g (A.comp T) x := (A.hasFDerivAt.comp x hT).const_add z
  have d0 : HasFDerivAt (d∘g) (P.comp (A.comp T)) x := D.hasFDerivAt.comp x dg
  have e0 : (fun _ : E=>(0:ℝ))=ᶠ[𝓝 x] d∘g := zero.mono (fun _ v=>v.symm)
  have zP : P.comp (A.comp T)=0 :=
    (d0.congr_of_eventuallyEq e0).unique (hasFDerivAt_const (c:=(0:ℝ)) x)
  have tan (y : E) : P (A (fderiv ℝ f x y,y))=0 := by
    have e := congrArg (fun F : E→L[ℝ]ℝ=>F y) zP
    exact e
  intro v
  let a := v.1-fderiv ℝ f x v.2
  have split : v=a • ((1:ℝ),(0:E))+(fderiv ℝ f x v.2,v.2) := by
    apply Prod.ext
    · change v.1=a*1+fderiv ℝ f x v.2
      unfold a
      ring
    · change v.2=a • (0:E)+v.2
      rw [smul_zero,zero_add]
  change P (A v)=P (A (1,0))*a
  conv_lhs => rw [split]
  rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,tan,add_zero,mul_comm]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_physical_defining_scalar_reads_exact_height_conormal

