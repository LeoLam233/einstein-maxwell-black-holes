import TOD6_HORIZON_ACTUAL_GRAPHCOS_JOINT_C1_R2

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_verticalDeriv_continuousOn_of_joint_C1
    (f : ℝ × SpaceModel → ℝ) {O : Set (ℝ × SpaceModel)} (hO : IsOpen O)
    (hf : ∀ y ∈ O, ContDiffAt ℝ 1 f y) :
    ContinuousOn (fun p : ℝ × SpaceModel => deriv (fun t => f (t,p.2)) p.1) O := by
  have hCD : ContDiffOn ℝ 1 f O := fun p hp => (hf p hp).contDiffWithinAt
  have hDF := hCD.continuousOn_fderiv_of_isOpen hO (by norm_num)
  apply (hDF.clm_apply continuousOn_const).congr
  intro p hp
  have hh := (hf p hp).differentiableAt (by norm_num : (1:WithTop ENat) ≠ 0)
  have hP : HasDerivAt (fun t : ℝ => (t,p.2)) (1,0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hh.hasFDerivAt.comp_hasDerivAt p.1 hP).deriv

end
end EMClassification
#print axioms EMClassification.horizon_verticalDeriv_continuousOn_of_joint_C1
