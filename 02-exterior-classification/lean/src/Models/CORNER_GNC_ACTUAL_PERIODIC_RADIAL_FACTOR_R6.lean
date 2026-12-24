import TOD2_CORNER_GNC_ACTUAL_RADIAL_FACTOR_SMOOTH_R5

/-! The exact two-sided radial factor respects the original finite time period. -/
namespace EMClassification.WedgeEdge
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval
noncomputable section
set_option autoImplicit false

theorem gnc_actual_radial_segment_commutes_same_time_translation
    (x:SpaceTimeModel) (T s:ℝ) :
    gncActualRadialSegment (x+T • eAxis 0) s=gncActualRadialSegment x s+T • eAxis 0 := by
  have z : axisRead 1 (eAxis 0)=0 := by simp [axisRead,eAxis]
  have R : axisRead 1 (x+T • eAxis 0)=axisRead 1 x := by rw [map_add,map_smul,z,smul_zero,add_zero]
  unfold gncActualRadialSegment gncActualRadialFoot
  rw [R]
  abel

theorem gnc_actual_periodic_physical_partial_same_translation
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (H:ContDiffOn ℝ ∞ f O) (T:ℝ) (P:∀x∈O,f (x+T • eAxis 0)=f x)
    (x:SpaceTimeModel) (X:x∈O) (TX:x+T • eAxis 0∈O) (i:Ix4) :
    chartPartial f (x+T • eAxis 0) i=chartPartial f x i := by
  let S:=fun y:SpaceTimeModel=>y+T • eAxis 0
  have A : HasFDerivAt S (ContinuousLinearMap.id ℝ SpaceTimeModel) x := (hasFDerivAt_id (𝕜:=ℝ) x).add_const _
  have Y : DifferentiableAt ℝ f (S x) :=
    ((H _ TX).contDiffAt (o.mem_nhds TX)).differentiableAt (by simp)
  have F := Y.hasFDerivAt.comp x A
  have J : (fun y=>f (S y))=ᶠ[𝓝 x] f :=
    (show ∀ᶠy in 𝓝 x,y∈O from o.mem_nhds X).mono P
  have Q : fderiv ℝ f (S x)=fderiv ℝ f x := by
    rw [←J.fderiv_eq]
    change fderiv ℝ f (S x)=fderiv ℝ (f ∘ S) x
    rw [F.fderiv,ContinuousLinearMap.comp_id]
  exact congrArg (fun D:SpaceTimeModel→L[ℝ]ℝ=>D (eAxis i)) Q

theorem gnc_actual_same_radial_factor_is_periodic
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (P:ℝ)
    (T:∀z∈O,z+P • eAxis 0∈O) (period:∀z∈O,f (z+P • eAxis 0)=f z)
    (S:∀x∈O,MapsTo (gncActualRadialSegment x) (Icc (0:ℝ) 1) O) :
    ∀x∈O,gncActualNormalizedRadialQuotient f (x+P • eAxis 0)=gncActualNormalizedRadialQuotient f x := by
  intro x X
  unfold gncActualNormalizedRadialQuotient
  apply intervalIntegral.integral_congr
  intro s R
  have Z : gncActualRadialSegment x s∈O := S x X (by rwa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at R)
  change chartPartial f (gncActualRadialSegment (x+P • eAxis 0) s) 1=
    chartPartial f (gncActualRadialSegment x s) 1
  rw [gnc_actual_radial_segment_commutes_same_time_translation]
  exact gnc_actual_periodic_physical_partial_same_translation f O o F P period _ Z (T _ Z) 1

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_periodic_physical_partial_same_translation
#print axioms EMClassification.WedgeEdge.gnc_actual_same_radial_factor_is_periodic

