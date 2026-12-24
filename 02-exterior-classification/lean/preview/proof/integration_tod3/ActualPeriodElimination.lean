import integration_tod3.PairedFluxDefectCoercion
import EINSTEIN_MAXWELL
import Mathlib.Tactic.Linarith

/-! C30R L5070–5077 then L3216–3229. Only after the same scalar-spin
defect is zero do the magnetic variables and the individual period
charges disappear. The stationary global primitive is read in the
actual chart derivative slots, not posited upstream of the energy. -/
namespace EMClassification.Tod3.Recovery

open EMClassification.Tod3.PairedGeometry

noncomputable section

theorem actual_zero_defect_fields (S : ActualPairSlot) (h : defectQuadratic S=0) :
    S.K₂=0 ∧ S.E₁=0 ∧ S.B₁=0 ∧ S.c=0 ∧ S.magnetic=0 := by
  unfold defectQuadratic at h
  have sk := S.K_nonneg
  have se := norm_sq3_nonneg S.E₁
  have sb := norm_sq3_nonneg S.B₁
  have sc := norm_sq3_nonneg S.c
  have K : S.K₂=0 := by linarith only [h,sk,se,sb,sc]
  have E : S.E₁=0 := (norm_sq3_zero _).1 (by linarith only [h,sk,se,sb,sc])
  have B : S.B₁=0 := (norm_sq3_zero _).1 (by linarith only [h,sk,se,sb,sc])
  have C : S.c=0 := (norm_sq3_zero _).1 (by linarith only [h,sk,se,sb,sc])
  refine ⟨K,E,B,C,?_⟩
  rw [S.B_exact,E,B,C]
  simp [qRaw]

theorem every_own_period_vanishes {ι : Type*}
    (period flux : ι→ℝ) (κ : ℝ) (genuine : ∀ i,period i= -κ*flux i)
    (each_flux_zero : ∀ i,flux i=0) : ∀ i,period i=0 := by
  intro i
  rw [genuine i,each_flux_zero i,mul_zero]

def trueTimePrimitive (D : SpaceTimeModel→ℝ) (wSpatial : SpaceTimeModel→Ix4→ℝ)
    (x : SpaceTimeModel) (i : Ix4) : ℝ := if i=0 then 1-D x else wSpatial x i

def chartExteriorOne (W : SpaceTimeModel→Ix4→ℝ) (x : SpaceTimeModel)
    (i j : Ix4) : ℝ :=
  chartPartial (fun y=>W y j) x i-chartPartial (fun y=>W y i) x j

theorem chart_partial_one_sub {D : SpaceTimeModel→ℝ} {x : SpaceTimeModel} (hd : DifferentiableAt ℝ D x)
    (i : Ix4) : chartPartial (fun y=>1-D y) x i = -chartPartial D x i := by
  unfold chartPartial
  have C : HasFDerivAt (𝕜:=ℝ) (fun _ : SpaceTimeModel=>(1:ℝ)) 0 x := hasFDerivAt_const (𝕜:=ℝ) _ _
  have H : HasFDerivAt (𝕜:=ℝ) (fun y=>1-D y) (0-fderiv ℝ D x) x := C.sub hd.hasFDerivAt
  rw [H.fderiv]
  simp

theorem actual_global_primitive_chart (D : SpaceTimeModel→ℝ) (wSpatial : SpaceTimeModel→Ix4→ℝ)
    (Θ : Cov2) (x : SpaceTimeModel) (hd : DifferentiableAt ℝ D x)
    (stat : ∀ i, i≠0→chartPartial (fun y=>wSpatial y i) x 0=0)
    (theta00 : Θ x 0 0=0)
    (theta0j : ∀ j,j≠0→Θ x 0 j=chartPartial D x j)
    (thetai0 : ∀ i,i≠0→Θ x i 0= -chartPartial D x i)
    (zero_curvature : ∀ i j,i≠0→j≠0→Θ x i j=chartExteriorOne wSpatial x i j) :
    ∀ i j,chartExteriorOne (trueTimePrimitive D wSpatial) x i j=Θ x i j := by
  intro i j
  by_cases hi : i=0 <;> by_cases hj : j=0
  · subst i j
    simpa [chartExteriorOne] using theta00.symm
  · subst i
    simp [chartExteriorOne,trueTimePrimitive,hj,stat j hj,theta0j j hj,chart_partial_one_sub hd]
  · subst j
    simp [chartExteriorOne,trueTimePrimitive,hi,stat i hi,thetai0 i hi,chart_partial_one_sub hd]
  · exact (by simpa [chartExteriorOne,trueTimePrimitive,hi,hj] using (zero_curvature i j hi hj).symm)

#print axioms actual_zero_defect_fields
#print axioms every_own_period_vanishes
#print axioms actual_global_primitive_chart

end
end EMClassification.Tod3.Recovery
