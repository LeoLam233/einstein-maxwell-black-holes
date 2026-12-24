import TOD2_CORNER_GNC_ACTUAL_RICCI_TIME_VARIATION_R2
import TOD2_REALIZATION_KN_PHYSICAL_SCALING_ACTUAL_CONNECTION_R2

/-! C30R L2125–L2127: exact derivative of the original physical
Maxwell stress. The variation in each summand is in g, g⁻¹, F
or its same raised two-form; no angular or r derivative of any
variation enters the stress. -/
namespace EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryRicci EMClassification.KNConverse
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def gncActualDotSlot (A:Cov2) (x:SpaceTimeModel) (i j:Ix4) : ℝ :=
  chartPartial (fun z=>A z i j) x 0

private theorem gnc_actual_partial_triple
    (a b c:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (A:DifferentiableAt ℝ a x) (B:DifferentiableAt ℝ b x) (C:DifferentiableAt ℝ c x) :
    chartPartial (fun z=>a z*b z*c z) x 0 =
      chartPartial a x 0*b x*c x+a x*chartPartial b x 0*c x+a x*b x*chartPartial c x 0 := by
  rw [actual_written_partial_mul (fun z=>a z*b z) c x 0 (A.mul B) C,
    actual_written_partial_mul a b x 0 A B]
  ring

theorem gnc_actual_time_derivative_of_same_raised_Maxwell
    (g F:Cov2) (x:SpaceTimeModel) (i j:Ix4)
    (D:∀ i j:Ix4,DifferentiableAt ℝ (fun z=>((g z)⁻¹) i j) x)
    (V:∀ i j:Ix4,DifferentiableAt ℝ (fun z=>F z i j) x) :
    let Q:=fun z=>(g z)⁻¹
    gncActualDotSlot (raiseTwo g F) x i j =
      ∑ a:Ix4,∑ b:Ix4,
        (gncActualDotSlot Q x i a*Q x j b*F x a b+Q x i a*gncActualDotSlot Q x j b*F x a b+
          Q x i a*Q x j b*gncActualDotSlot F x a b) := by
  let Q:=fun z=>(g z)⁻¹
  let H := fun a b:Ix4=>fun z=>Q z i a*Q z j b*F z a b
  have dH (a b:Ix4) : DifferentiableAt ℝ (H a b) x :=
    ((D i a).mul (D j b)).mul (V a b)
  have dB (a:Ix4) : DifferentiableAt ℝ (fun z=>∑ b:Ix4,H a b z) x := by
    change DifferentiableAt ℝ (∑ b:Ix4,H a b) x
    exact DifferentiableAt.sum fun b _=>dH a b
  change chartPartial (fun z=>∑ a:Ix4,∑ b:Ix4,H a b z) x 0=_
  rw [actual_partial_fun_sum _ x 0 dB]
  apply Finset.sum_congr rfl
  intro a _
  rw [actual_partial_fun_sum (H a) x 0 (dH a)]
  apply Finset.sum_congr rfl
  intro b _
  exact gnc_actual_partial_triple _ _ _ x (D i a) (D j b) (V a b)

theorem gnc_actual_time_derivative_of_same_Maxwell_stress
    (g F:Cov2) (x:SpaceTimeModel) (i j:Ix4)
    (G:∀ i j:Ix4,DifferentiableAt ℝ (fun z=>g z i j) x)
    (D:∀ i j:Ix4,DifferentiableAt ℝ (fun z=>((g z)⁻¹) i j) x)
    (V:∀ i j:Ix4,DifferentiableAt ℝ (fun z=>F z i j) x) :
    let Q:=fun z=>(g z)⁻¹
    let B:=raiseTwo g F
    let C:=fun z=>∑ a:Ix4,∑ b:Ix4,F z a b*B z a b
    chartPartial (fun z=>emStress g F z i j) x 0 =
      (∑ a:Ix4,∑ b:Ix4,
        (gncActualDotSlot F x i a*Q x a b*F x j b+F x i a*gncActualDotSlot Q x a b*F x j b+
          F x i a*Q x a b*gncActualDotSlot F x j b))-
      ((gncActualDotSlot g x i j/4)*C x+(g x i j/4)*
        (∑ a:Ix4,∑ b:Ix4,(gncActualDotSlot F x a b*B x a b+F x a b*gncActualDotSlot B x a b))) := by
  let Q := fun z=>(g z)⁻¹
  let B := raiseTwo g F
  let H := fun a b:Ix4=>fun z=>F z i a*Q z a b*F z j b
  let U := fun z=>∑ a:Ix4,∑ b:Ix4,H a b z
  let C := fun z=>∑ a:Ix4,∑ b:Ix4,F z a b*B z a b
  let A := fun z=>g z i j/4
  have sumDiff (J:Ix4→Ix4→SpaceTimeModel→ℝ)
      (dJ:∀ a b,DifferentiableAt ℝ (J a b) x) :
      DifferentiableAt ℝ (fun z=>∑ a:Ix4,∑ b:Ix4,J a b z) x := by
    have Q : DifferentiableAt ℝ (∑ a:Ix4,∑ b:Ix4,J a b) x :=
      DifferentiableAt.sum fun a _=>DifferentiableAt.sum fun b _=>dJ a b
    have E : (fun z=>∑ a:Ix4,∑ b:Ix4,J a b z)=(∑ a:Ix4,∑ b:Ix4,J a b) := by
      funext z
      simp only [Finset.sum_apply]
    rw [E]
    exact Q
  have sumRead (J:Ix4→Ix4→SpaceTimeModel→ℝ)
      (dJ:∀ a b,DifferentiableAt ℝ (J a b) x) :
      chartPartial (fun z=>∑ a:Ix4,∑ b:Ix4,J a b z) x 0=
        ∑ a:Ix4,∑ b:Ix4,chartPartial (J a b) x 0 := by
    have d1 (a:Ix4) : DifferentiableAt ℝ (fun z=>∑ b:Ix4,J a b z) x := by
      change DifferentiableAt ℝ (∑ b:Ix4,J a b) x
      exact DifferentiableAt.sum fun b _=>dJ a b
    rw [actual_partial_fun_sum _ x 0 d1]
    apply Finset.sum_congr rfl
    intro a _
    exact actual_partial_fun_sum (J a) x 0 (dJ a)
  have db (a b:Ix4) : DifferentiableAt ℝ (fun z=>B z a b) x := by
    change DifferentiableAt ℝ (fun z=>∑ r:Ix4,∑ s:Ix4,Q z a r*Q z b s*F z r s) x
    exact sumDiff _ (fun r s=>((D a r).mul (D b s)).mul (V r s))
  have dH (a b:Ix4) : DifferentiableAt ℝ (H a b) x :=
    ((V i a).mul (D a b)).mul (V j b)
  have dU : DifferentiableAt ℝ U x := sumDiff H dH
  have dC : DifferentiableAt ℝ C x := sumDiff _ fun a b=>(V a b).mul (db a b)
  have dA : DifferentiableAt ℝ A x := by
    unfold A
    simp only [div_eq_mul_inv]
    exact (G i j).mul (differentiableAt_const _)
  have A0 : chartPartial A x 0=gncActualDotSlot g x i j/4 := by
    have T := kn_scaling_actual_chart_partial (fun z=>g z i j) x (1/4) 0 (G i j)
    have E : A=(fun z=>(1/4:ℝ)*g z i j) := by funext z;unfold A;ring
    rw [E,T]
    unfold gncActualDotSlot
    ring
  have U0 := sumRead H dH
  have C0 := sumRead (fun a b z=>F z a b*B z a b) (fun a b=>(V a b).mul (db a b))
  have H0 (a b:Ix4) : chartPartial (H a b) x 0=
      gncActualDotSlot F x i a*Q x a b*F x j b+F x i a*gncActualDotSlot Q x a b*F x j b+
        F x i a*Q x a b*gncActualDotSlot F x j b :=
    gnc_actual_partial_triple _ _ _ x (V i a) (D a b) (V j b)
  have R0 (a b:Ix4) : chartPartial (fun z=>F z a b*B z a b) x 0=
      gncActualDotSlot F x a b*B x a b+F x a b*gncActualDotSlot B x a b :=
    actual_written_partial_mul _ _ x 0 (V a b) (db a b)
  have sub : chartPartial (fun z=>U z-A z*C z) x 0=
      chartPartial U x 0-chartPartial (fun z=>A z*C z) x 0 := by
    change fderiv ℝ (U-A*C) x (eAxis 0)=_
    have M : HasFDerivAt (fun z=>A z*C z) _ x := dA.hasFDerivAt.mul dC.hasFDerivAt
    rw [(dU.hasFDerivAt.sub (dA.hasFDerivAt.mul dC.hasFDerivAt)).fderiv]
    unfold chartPartial
    rw [M.fderiv]
    rfl
  change chartPartial (fun z=>U z-A z*C z) x 0=_
  rw [sub,actual_written_partial_mul A C x 0 dA dC,A0,U0]
  change chartPartial C x 0=_ at C0
  rw [C0]
  simp only [H0,R0]
  rfl

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_time_derivative_of_same_raised_Maxwell
#print axioms EMClassification.WedgeEdge.gnc_actual_time_derivative_of_same_Maxwell_stress
