import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! C30R L1918–1927. Finite stationary averaging has derivative
exactly one in the same physical flow direction when the two
genuine section endpoints read 0 and 1. -/
namespace EMClassification
open Set Filter Function
open scoped Manifold Topology
noncomputable section
set_option autoImplicit false

theorem original_stationary_interval_average_shift_derivative
    (f:ℝ→ℝ) (hf:Continuous f) (H:ℝ) (lo:f (-H)=0) (hi:f H=1) :
    HasDerivAt (fun t:ℝ=>∫ s in -H..H,f (s+t)) 1 0 := by
  let F := fun t:ℝ=>∫ u in 0..t,f u
  have d (t:ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      (hf.continuousOn.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) isOpen_univ t (by simp)) hf.continuousAt
  have translate (a:ℝ) : HasDerivAt (fun t:ℝ=>a+t) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add a
  have H₁ : HasDerivAt (fun t:ℝ=>F (H+t)) (f H) 0 := by
    have K : HasDerivAt F (f (H+0)) (H+0) := d _
    simpa only [Function.comp_def,add_zero,mul_one] using K.comp 0 (translate H)
  have H₀ : HasDerivAt (fun t:ℝ=>F (-H+t)) (f (-H)) 0 := by
    have K : HasDerivAt F (f (-H+0)) (-H+0) := d _
    simpa only [Function.comp_def,add_zero,mul_one] using K.comp 0 (translate (-H))
  have R := H₁.sub H₀
  rw [lo,hi,sub_zero] at R
  have E : (fun t:ℝ=>F (H+t)-F (-H+t))=(fun t:ℝ=>∫ s in -H..H,f (s+t)) := by
    funext t
    rw [intervalIntegral.integral_comp_add_right]
    have K := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hf.intervalIntegrable 0 (-H+t)) (hf.intervalIntegrable (-H+t) (H+t))
    change F (-H+t)+(∫ s in (-H+t)..(H+t),f s)=F (H+t) at K
    linarith only [K]
  change HasDerivAt (fun t : ℝ => F (H+t)-F (-H+t)) 1 0 at R
  rwa [E] at R

theorem original_actual_stationary_average_reads_same_generator
    {M:Type*} (φ:StationaryFlow M) (V:M→ℝ) (p:M) (H:ℝ)
    (continuousOrbit:Continuous (fun s:ℝ=>V (φ.eval s p)))
    (lo:V (φ.eval (-H) p)=0) (hi:V (φ.eval H p)=1) :
    HasDerivAt (fun t:ℝ=>∫ s in -H..H,V (φ.eval s (φ.eval t p))) 1 0 := by
  have R := original_stationary_interval_average_shift_derivative
    (fun s:ℝ=>V (φ.eval s p)) continuousOrbit H lo hi
  have E : (fun t:ℝ=>∫ s in -H..H,V (φ.eval (s+t) p))=
      (fun t:ℝ=>∫ s in -H..H,V (φ.eval s (φ.eval t p))) := by
    funext t
    apply intervalIntegral.integral_congr
    intro s _
    exact congrArg V (φ.add s t p)
  rwa [E] at R

end
end EMClassification
#print axioms EMClassification.original_stationary_interval_average_shift_derivative
#print axioms EMClassification.original_actual_stationary_average_reads_same_generator
