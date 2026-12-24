import TOD4_CORNER_ACTUAL_RADIAL_ANGLE_SURJECTIVITY_AND_ESCAPE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The signed pullback density of the variable-angle shear
has the same integral. Its defect is an exact derivative along
the original angle action. The formula remains valid even if
the angular map is critical or has negative Jacobian. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology Interval
noncomputable section
variable {Y : Type*} [TopologicalSpace Y]

def actualOriginalAngleSignedPrimitive
    (P : ℝ→Y→Y) (h f : Y→ℝ) (y : Y) : ℝ :=
  ∫ s in (-h y)..0,f (P s y)

theorem actualOriginalAngleSignedPrimitive_true_flow_derivative
    (P : ℝ→Y→Y) (h f : Y→ℝ)
    (pc : Continuous (fun z : ℝ×Y=>P z.1 z.2)) (fc : Continuous f)
    (id : ∀ y,P 0 y=y) (group : ∀ s t y,P (s+t) y=P s (P t y))
    (y : Y) (h₁ : ℝ) (hd : HasDerivAt (fun t=>h (P t y)) h₁ 0) :
    HasDerivAt (fun t=>actualOriginalAngleSignedPrimitive P h f (P t y))
      (f y-(1-h₁)*f (P (-h y) y)) 0 := by
  let g := fun t : ℝ=>f (P t y)
  let B := fun t : ℝ=>∫ s in (0:ℝ)..t,g s
  have gc : Continuous g := fc.comp (pc.comp (continuous_id.prodMk continuous_const))
  have bd (t : ℝ) : HasDerivAt B (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (gc.intervalIntegrable _ _)
      (gc.continuousOn.stronglyMeasurableAtFilter (μ:=volume) isOpen_univ t (by simp)) gc.continuousAt
  have E (t : ℝ) : actualOriginalAngleSignedPrimitive P h f (P t y)=
      B t-B (t-h (P t y)) := by
    let W := fun s : ℝ=>B (t+s)
    have A (s : ℝ) (_ : s∈uIcc (-h (P t y)) 0) :
        HasDerivAt W (f (P s (P t y))) s := by
      have k : HasDerivAt (fun z : ℝ=>t+z) 1 s := (hasDerivAt_id s).const_add t
      have g' : g (t+s)=f (P s (P t y)) := by
        change f (P (t+s) y)=_
        rw [add_comm t s,group]
      have Z := (bd (t+s)).comp s k
      change HasDerivAt W (g (t+s)*1) s at Z
      rw [mul_one,g'] at Z
      exact Z
    have I : IntervalIntegrable (fun s=>f (P s (P t y))) volume (-h (P t y)) 0 :=
      (fc.comp (pc.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
    have V := intervalIntegral.integral_eq_sub_of_hasDerivAt A I
    simpa only [actualOriginalAngleSignedPrimitive,W,add_zero,sub_eq_add_neg] using V
  simp_rw [E]
  have k : HasDerivAt (fun t=>t-h (P t y)) (1-h₁) (0:ℝ) := (hasDerivAt_id _).sub hd
  have L : HasDerivAt (fun t=>B (t-h (P t y))) (g (-h y)*(1-h₁)) 0 := by
    have v : (0:ℝ)-h (P 0 y)= -h y := by rw [id,zero_sub]
    have Z := (bd ((0:ℝ)-h (P 0 y))).comp (0:ℝ) k
    change HasDerivAt (fun t=>B (t-h (P t y))) (g (0-h (P 0 y))*(1-h₁)) 0 at Z
    rwa [v] at Z
  have U : HasDerivAt B (f y) 0 := by
    simpa only [g,id] using bd (0:ℝ)
  have Z := U.sub L
  change HasDerivAt (fun t=>B t-B (t-h (P t y))) (f y-g (-h y)*(1-h₁)) 0 at Z
  change HasDerivAt (fun t=>B t-B (t-h (P t y))) (f y-(1-h₁)*g (-h y)) 0
  rwa [mul_comm (1-h₁)] 

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalAngleSignedPrimitive_true_flow_derivative