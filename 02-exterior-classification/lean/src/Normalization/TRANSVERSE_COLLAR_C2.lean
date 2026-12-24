import TOD2_NORM_TRANSVERSE_NORMALIZED_COLLAR_MAP

namespace EMClassification
open Set Filter Function Tod4
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1750000
theorem norm_physical_transverse_collar_point_C2
    (Z : ℝ) (hZ : 0<Z) (v : NormPlane→ℝ) (a : NormTransverseCylinder)
    (hv : ContDiffAt ℝ 2 v a.2) :
    ContDiffAt ℝ 2 (normPhysicalTransverseCollarPoint Z v) a := by
  have U : ContDiffAt ℝ 2 (fun x:NormPlane=>normTransverseRadius Z x) a.2 := by
    unfold normTransverseRadius
    apply ContDiffAt.sqrt
    · fun_prop
    · nlinarith only [sq_pos_of_pos hZ,sq_nonneg a.2.1,sq_nonneg a.2.2]
  have B : ContDiffAt ℝ 2 (fun z:NormTransverseCylinder=>z.1*normTransverseRadius Z z.2) a :=
    contDiffAt_fst.mul (U.comp a contDiffAt_snd)
  have height : ContDiffAt ℝ 2 (fun z=>Z+v z.2+z.1*normTransverseRadius Z z.2) a :=
    (contDiffAt_const.add (hv.comp a contDiffAt_snd)).add B
  unfold normPhysicalTransverseCollarPoint
  exact (((contDiffAt_fst.comp a contDiffAt_snd).smul contDiffAt_const).add
    ((contDiffAt_snd.comp a contDiffAt_snd).smul contDiffAt_const)).add
    (height.smul contDiffAt_const)

end
end EMClassification
#print axioms EMClassification.norm_physical_transverse_collar_point_C2
