import TOD2_NORM_KILLING_SCALAR_TRANSPORT_R2
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! C30R L388–390, exact differentiation of the leading
Killing row plus its genuine moving-frame connection term.
All coefficients and values are on the same original cut. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators Topology
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 1300000
local notation "E" => SpaceModel

theorem norm_actual_KID_second_from_transport_germ
    (T L : E→ℝ) (C V : E→Ix4→ℝ) (x U W : E)
    (same : (fun y=>fderiv ℝ T y U)=ᶠ[𝓝 x] (fun y=>L y+∑a,C y a*V y a))
    (l : DifferentiableAt ℝ L x)
    (c : ∀a,DifferentiableAt ℝ (fun y=>C y a) x)
    (v : ∀a,DifferentiableAt ℝ (fun y=>V y a) x) :
    fderiv ℝ (fun y=>fderiv ℝ T y U) x W=
      fderiv ℝ L x W+
        ∑a,(fderiv ℝ (fun y=>C y a) x W*V x a+C x a*fderiv ℝ (fun y=>V y a) x W) := by
  classical
  let H := fun a:Ix4=>fun y:E=>C y a*V y a
  have dh (a : Ix4) (_ : a∈Finset.univ) : DifferentiableAt ℝ (H a) x := (c a).mul (v a)
  have ss : DifferentiableAt ℝ (fun y=>∑a,H a y) x := by
    exact DifferentiableAt.fun_sum dh
  have sum : fderiv ℝ (fun y=>∑a,H a y) x W=∑a,fderiv ℝ (H a) x W := by
    have z := congrArg (fun P:E→L[ℝ]ℝ=>P W) (fderiv_fun_sum dh)
    simpa only [sum_apply] using z
  have plus := congrArg (fun P:E→L[ℝ]ℝ=>P W) (fderiv_fun_add l ss)
  calc
    _ = fderiv ℝ (fun y=>L y+∑a,H a y) x W :=
      congrArg (fun P:E→L[ℝ]ℝ=>P W) same.fderiv_eq
    _ = fderiv ℝ L x W+∑a,fderiv ℝ (H a) x W := by
      rw [←sum]
      simpa only [add_apply] using plus
    _ = _ := by
      apply congrArg (fun d:ℝ=>fderiv ℝ L x W+d)
      apply Finset.sum_congr rfl
      intro a _
      have q := congrArg (fun P:E→L[ℝ]ℝ=>P W) (fderiv_fun_mul (c a) (v a))
      change fderiv ℝ (fun y=>C y a*V y a) x W=_
      simp only [add_apply,smul_apply,smul_eq_mul] at q
      exact q.trans (by ring)

theorem norm_actual_KID_second_derivative_scalar_budget
    (T L : E→ℝ) (C V : E→Ix4→ℝ) (x U W : E)
    (same : (fun y=>fderiv ℝ T y U)=ᶠ[𝓝 x] (fun y=>L y+∑a,C y a*V y a))
    (l : DifferentiableAt ℝ L x)
    (c : ∀a,DifferentiableAt ℝ (fun y=>C y a) x)
    (v : ∀a,DifferentiableAt ℝ (fun y=>V y a) x)
    (A A₁ B B₁ S : ℝ) (a0 : 0≤A) (a1 : 0≤A₁)
    (priceL : |fderiv ℝ L x W|≤S)
    (priceC : ∀a,|C x a|≤A)
    (pricedC : ∀a,|fderiv ℝ (fun y=>C y a) x W|≤A₁)
    (priceV : ∀a,|V x a|≤B)
    (pricedV : ∀a,|fderiv ℝ (fun y=>V y a) x W|≤B₁) :
    |fderiv ℝ (fun y=>fderiv ℝ T y U) x W|≤S+4*(A₁*B+A*B₁) := by
  rw [norm_actual_KID_second_from_transport_germ T L C V x U W same l c v]
  simp only [Finset.sum_add_distrib]
  let P := ∑a,fderiv ℝ (fun y=>C y a) x W*V x a
  let Q := ∑a,C x a*fderiv ℝ (fun y=>V y a) x W
  have p : |P|≤4*A₁*B := norm_four_slots_bounded_scalar_pairing
    (fun a=>fderiv ℝ (fun y=>C y a) x W) (V x) A₁ B a1 pricedC priceV
  have q : |Q|≤4*A*B₁ := norm_four_slots_bounded_scalar_pairing
    (C x) (fun a=>fderiv ℝ (fun y=>V y a) x W) A B₁ a0 priceC pricedV
  change |fderiv ℝ L x W+(P+Q)|≤_
  exact ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le P Q))).trans
    ((add_le_add priceL (add_le_add p q)).trans_eq (by ring))

end
end EMClassification
#print axioms EMClassification.norm_actual_KID_second_from_transport_germ
#print axioms EMClassification.norm_actual_KID_second_derivative_scalar_budget

