import TOD2_CORNER_GNC_ACTUAL_INVERSE_AND_CHRISTOFFEL_R3

/-! C30R L2080–2096: sheet values of the *original* normal
connection and null second fundamental form, using the actual
coordinate derivative r and genuine metric with GNC entries. -/
namespace EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def gncActualRadialMetric (f h₁ h₂ γ₁₁ γ₁₂ γ₂₂:SpaceTimeModel→ℝ) : Cov2 :=
  gncWrittenMetric (fun z=>axisRead 1 z*f z) (fun z=>axisRead 1 z*h₁ z)
    (fun z=>axisRead 1 z*h₂ z) γ₁₁ γ₁₂ γ₂₂

theorem gnc_actual_radial_factor_first
    (f:SpaceTimeModel→ℝ) (x:SpaceTimeModel) (hx:axisRead 1 x=0)
    (D:DifferentiableAt ℝ f x) (i:GIx) :
    chartPartial (fun z=>axisRead 1 z*f z) x i=
      if i=1 then f x else 0 := by
  have R := (axisRead 1).hasFDerivAt.mul D.hasFDerivAt
  change HasFDerivAt (fun z=>axisRead 1 z*f z) _ x at R
  unfold chartPartial
  rw [R.fderiv]
  change axisRead 1 x*(fderiv ℝ f x (eAxis i))+(f x)*axisRead 1 (eAxis i)=_
  rw [hx,zero_mul,zero_add]
  by_cases e:i=1
  · subst i
    simp [axisRead,eAxis]
  · simp [axisRead,eAxis,e,Ne.symm e]

theorem gnc_original_sheet_reads_nonaffinity_and_normal_connection
    (f h₁ h₂ γ₁₁ γ₁₂ γ₂₂:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (hx:axisRead 1 x=0) (df:DifferentiableAt ℝ f x)
    (d₁:DifferentiableAt ℝ h₁ x) (d₂:DifferentiableAt ℝ h₂ x)
    (S:gncScreenDet (γ₁₁ x) (γ₁₂ x) (γ₂₂ x)≠0) :
    let g := gncActualRadialMetric f h₁ h₂ γ₁₁ γ₁₂ γ₂₂
    christoffel g x 0 0 0= -f x/2 ∧
      christoffel g x 0 2 0= -h₁ x/2 ∧
      christoffel g x 0 3 0= -h₂ x/2 := by
  let a := fun z=>axisRead 1 z*f z
  let b := fun z=>axisRead 1 z*h₁ z
  let c := fun z=>axisRead 1 z*h₂ z
  let g := gncWrittenMetric a b c γ₁₁ γ₁₂ γ₂₂
  have C i j : christoffel g x 0 i j=
       -chartPartial (fun z=>g z i j) x 1/2 :=
    gnc_written_true_time_Christoffel a b c γ₁₁ γ₁₂ γ₂₂ x S i j
  change christoffel g x 0 0 0= -f x/2 ∧
      christoffel g x 0 2 0= -h₁ x/2 ∧ christoffel g x 0 3 0= -h₂ x/2
  rw [C,C,C]
  change -chartPartial a x 1/2= -f x/2 ∧ -chartPartial b x 1/2= -h₁ x/2 ∧
    -chartPartial c x 1/2= -h₂ x/2
  simp [a,b,c,gnc_actual_radial_factor_first,hx,df,d₁,d₂]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_radial_factor_first
#print axioms EMClassification.WedgeEdge.gnc_original_sheet_reads_nonaffinity_and_normal_connection
