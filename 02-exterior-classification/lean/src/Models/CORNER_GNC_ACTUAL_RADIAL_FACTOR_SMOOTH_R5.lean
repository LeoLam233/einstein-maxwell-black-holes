import TOD2_CORNER_GNC_ACTUAL_TRUE_NORMAL_RADIAL_FACTOR_R3
import TOD2_NORM_ANALYSIS_ACTUAL_COMPACT_INTERVAL_ALL_FDERIV_R5

/-! Physical coefficients read from the same signed radial room.
The compact parameter integral is differentiated there, so the
coefficient on the sheet is the true original transverse word. -/
namespace EMClassification.WedgeEdge
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval
noncomputable section
set_option autoImplicit false

theorem gnc_actual_radial_segment_joint_smooth :
    ContDiff ℝ ∞ (fun w:SpaceTimeModel×ℝ=>gncActualRadialSegment w.1 w.2) := by
  unfold gncActualRadialSegment gncActualRadialFoot
  fun_prop

theorem gnc_actual_normalized_radial_quotient_smooth_in_same_room
    (f:SpaceTimeModel→ℝ) (O U:Set SpaceTimeModel) (o:IsOpen O) (u:IsOpen U)
    (F:ContDiffOn ℝ ∞ f O)
    (S:∀x∈U,MapsTo (gncActualRadialSegment x) (Icc (0:ℝ) 1) O) :
    ContDiffOn ℝ ∞ (gncActualNormalizedRadialQuotient f) U := by
  let L:=fun w:SpaceTimeModel×ℝ=>gncActualRadialSegment w.1 w.2
  have C : ContDiffOn ℝ ∞ (fun z=>chartPartial f z 1) O :=
    ((F.fderiv_of_isOpen o (by simp)).clm_apply contDiffOn_const)
  have A (x:SpaceTimeModel) (X:x∈U) (t:ℝ) (T:t∈Icc (0:ℝ) 1) :
      ContDiffAt ℝ ∞ (fun w=>chartPartial f (L w) 1) (x,t) := by
    have Y : L (x,t)∈O := S x X T
    exact ((C _ Y).contDiffAt (o.mem_nhds Y)).comp (x,t) gnc_actual_radial_segment_joint_smooth.contDiffAt
  exact gnc_actual_smooth_parameter_integral_on_open (fun w=>chartPartial f (L w) 1) U u A

set_option maxHeartbeats 1100000 in
theorem gnc_actual_original_physical_metric_gets_smooth_radial_factors
    (g:Cov2) (O:Set SpaceTimeModel) (o:IsOpen O)
    (C:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>g z i j) O)
    (S:∀x∈O,MapsTo (gncActualRadialSegment x) (Icc (0:ℝ) 1) O)
    (Gsym:∀x∈O,∀i j:Ix4,g x i j=g x j i)
    (row:∀x∈O,∀i:Ix4,g x i 1=(if i=0 then 1 else 0))
    (sheet:∀x∈O,axisRead 1 x=0→∀i:Ix4,i≠1→g x 0 i=0) :
    let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0)
    let h₁:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2)
    let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
    ContDiffOn ℝ ∞ f O ∧ ContDiffOn ℝ ∞ h₁ O ∧ ContDiffOn ℝ ∞ h₂ O ∧
    EqOn (gncActualRadialMetric f h₁ h₂ (fun z=>g z 2 2) (fun z=>g z 2 3) (fun z=>g z 3 3)) g O ∧
    ∀x∈O,axisRead 1 x=0→
      f x=chartPartial (fun z=>g z 0 0) x 1 ∧
      h₁ x=chartPartial (fun z=>g z 0 2) x 1 ∧
      h₂ x=chartPartial (fun z=>g z 0 3) x 1 := by
  intro f h₁ h₂
  have Sm (i:Ix4) := gnc_actual_normalized_radial_quotient_smooth_in_same_room _ O O o o (C 0 i) S
  have R (i:Ix4) (I:i≠1) (x:SpaceTimeModel) (X:x∈O) :
      g x 0 i=axisRead 1 x*gncActualNormalizedRadialQuotient (fun z=>g z 0 i) x :=
    gnc_actual_same_sheet_vanishing_gives_radial_factor _ O o ((C 0 i).of_le (by simp))
      (fun z Z R=>sheet z Z R i I) x (S x X)
  refine ⟨Sm 0,Sm 2,Sm 3,?_,fun x _ X=>⟨
    gnc_actual_normalized_radial_quotient_at_its_own_sheet _ x X,
    gnc_actual_normalized_radial_quotient_at_its_own_sheet _ x X,
    gnc_actual_normalized_radial_quotient_at_its_own_sheet _ x X⟩⟩
  intro x X
  have R0 := R 0 (by decide) x X
  have R₂ := R 2 (by decide) x X
  have R₃ := R 3 (by decide) x X
  change g x 0 0=axisRead 1 x*f x at R0
  change g x 0 2=axisRead 1 x*h₁ x at R₂
  change g x 0 3=axisRead 1 x*h₂ x at R₃
  have A0 : g x 0 1=1 := row x X 0
  have A1 : g x 1 1=0 := row x X 1
  have A2 : g x 2 1=0 := row x X 2
  have A3 : g x 3 1=0 := row x X 3
  have S0 := Gsym x X 1 0
  have S1 := Gsym x X 1 2
  have S2 := Gsym x X 1 3
  have S3 := Gsym x X 2 0
  have S4 := Gsym x X 3 0
  have S5 := Gsym x X 3 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gncActualRadialMetric,gncWrittenMetric,gncMetricMat,A0,A1,A2,A3,S0,S1,S2,S3,S4,S5,R0,R₂,R₃]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_normalized_radial_quotient_smooth_in_same_room
#print axioms EMClassification.WedgeEdge.gnc_actual_original_physical_metric_gets_smooth_radial_factors
