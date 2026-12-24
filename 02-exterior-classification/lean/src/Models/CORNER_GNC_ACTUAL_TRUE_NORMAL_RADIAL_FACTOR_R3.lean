import TOD2_CORNER_GNC_ACTUAL_TRUE_RADIAL_ROW_FROM_SAME_ARCS_R2
import TOD2_WEDGE_TRUE_ARC_INTEGRAL_FROM_SAME_HESSIAN_R5

/-! Actual Gaussian-chart radial division with the same two-sided
radius. This exact formula identifies the linear coefficient
both on and off the horizon; regularity is supplied separately
by differentiating the same compact parameter integral. -/
namespace EMClassification.WedgeEdge
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval
noncomputable section
set_option autoImplicit false

def gncActualRadialSegment (x:SpaceTimeModel) (t:ℝ) : SpaceTimeModel:=
  gncActualRadialFoot x+t • (axisRead 1 x • eAxis 1)

def gncActualNormalizedRadialQuotient (f:SpaceTimeModel→ℝ) (x:SpaceTimeModel) : ℝ:=
  ∫ t in (0:ℝ)..1,chartPartial f (gncActualRadialSegment x t) 1

theorem gnc_actual_normalized_radial_quotient_at_its_own_sheet
    (f:SpaceTimeModel→ℝ) (x:SpaceTimeModel) (R:axisRead 1 x=0) :
    gncActualNormalizedRadialQuotient f x=chartPartial f x 1 := by
  simp [gncActualNormalizedRadialQuotient,gncActualRadialSegment,gncActualRadialFoot,R]

theorem gnc_actual_same_radial_segment_factorization
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ 2 f O) (x:SpaceTimeModel)
    (S:MapsTo (gncActualRadialSegment x) (Icc (0:ℝ) 1) O) :
    f x-f (gncActualRadialFoot x)=axisRead 1 x*gncActualNormalizedRadialQuotient f x := by
  let L:=gncActualRadialSegment x
  let r:=axisRead 1 x
  have R0 : L 0=gncActualRadialFoot x := by simp only [L,gncActualRadialSegment,zero_smul,add_zero]
  have R1 : L 1=x := by
    simpa only [L,gncActualRadialSegment,one_smul] using (gnc_actual_radial_foot_same_sheet x).2
  have Ld (t:ℝ) : HasDerivAt L (r • eAxis 1) t := by
    change HasDerivAt (fun s:ℝ=>gncActualRadialFoot x+s • (r • eAxis 1)) (r • eAxis 1) t
    simpa only [one_smul] using
      (((hasDerivAt_id' t).smul_const (r • eAxis 1)).const_add (gncActualRadialFoot x))
  have dF (t:ℝ) (T:t∈[[ (0:ℝ),1 ]]) :
      HasDerivAt (f ∘ L) (r*chartPartial f (L t) 1) t := by
    have To : L t∈O := S (by rwa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at T)
    have C := ((F (L t) To).contDiffAt (o.mem_nhds To)).differentiableAt (by norm_num)
    simpa only [map_smul,smul_eq_mul,chartPartial] using C.hasFDerivAt.comp_hasDerivAt t (Ld t)
  have co : ContinuousOn (fun y=>chartPartial f y 1) O :=
    ((F.fderiv_of_isOpen o (by norm_num : (1:WithTop ENat)+1≤2)).clm_apply contDiffOn_const).continuousOn
  have LC : Continuous L := by unfold L gncActualRadialSegment;fun_prop
  have I : IntervalIntegrable (fun t=>r*chartPartial f (L t) 1) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
    exact continuousOn_const.mul (co.comp LC.continuousOn S)
  have A := intervalIntegral.integral_eq_sub_of_hasDerivAt dF I
  rw [intervalIntegral.integral_const_mul] at A
  change r*(∫t in (0:ℝ)..1,chartPartial f (L t) 1)=f (L 1)-f (L 0) at A
  rw [R0,R1] at A
  exact A.symm

theorem gnc_actual_same_sheet_vanishing_gives_radial_factor
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ 2 f O) (Z:∀x∈O,axisRead 1 x=0→f x=0)
    (x:SpaceTimeModel) (S:MapsTo (gncActualRadialSegment x) (Icc (0:ℝ) 1) O) :
    f x=axisRead 1 x*gncActualNormalizedRadialQuotient f x := by
  have A := gnc_actual_same_radial_segment_factorization f O o F x S
  have X : gncActualRadialFoot x∈O := by
    simpa only [gncActualRadialSegment,zero_smul,add_zero] using S
      (show (0:ℝ)∈Icc (0:ℝ) 1 from by norm_num)
  rwa [Z _ X (gnc_actual_radial_foot_same_sheet x).1,sub_zero] at A

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_normalized_radial_quotient_at_its_own_sheet
#print axioms EMClassification.WedgeEdge.gnc_actual_same_radial_segment_factorization
#print axioms EMClassification.WedgeEdge.gnc_actual_same_sheet_vanishing_gives_radial_factor
