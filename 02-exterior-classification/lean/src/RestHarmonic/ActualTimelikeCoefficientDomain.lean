import integration_tod3.RestActualJointFirstJetLinear
import Mathlib.Analysis.Matrix.Normed

/-! The coefficients live on the open set of genuinely
invertible timelike matrices, not on the graph of an
artificially independent collection of inverse metrics. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Tod4 StationaryRicci
open scoped Topology BigOperators ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

abbrev RestMetricMatrix := Matrix Ix4 Ix4 ℝ
def restTimelikeCoefficientDomain : Set RestMetricMatrix :=
  {G | G.det<0 ∧ G 0 0<0}

theorem restMetric_entry_contDiff (i j : Ix4) :
    ContDiff ℝ ∞ (fun G : RestMetricMatrix=>G i j) := by
  let L := restMatrixEntryLinear i j
  let B : RestMetricMatrix→L[ℝ]ℝ := L.mkContinuous 1 (fun G=>by
    change ‖G i j‖≤1*‖G‖
    simpa only [one_mul] using (Matrix.norm_entry_le_entrywise_sup_norm G (i:=i) (j:=j)))
  exact B.contDiff

theorem restMetric_det_contDiff :
    ContDiff ℝ ∞ (fun G : RestMetricMatrix=>G.det) := by
  exact contDiffOn_univ.mp
    (actualMatrix_det_contDiffOn univ (fun G : RestMetricMatrix=>G)
      (fun i j=>(restMetric_entry_contDiff i j).contDiffOn))

theorem restTimelikeCoefficientDomain_open : IsOpen restTimelikeCoefficientDomain :=
  (isOpen_lt restMetric_det_contDiff.continuous continuous_const).inter
    (isOpen_lt (restMetric_entry_contDiff 0 0).continuous continuous_const)

theorem restTimelike_volume_smooth :
    ContDiffOn ℝ ∞ (fun G : RestMetricMatrix=>Real.sqrt (-G.det)) restTimelikeCoefficientDomain :=
  restMetric_det_contDiff.contDiffOn.neg.sqrt (fun _ hG=>neg_ne_zero.mpr hG.1.ne)

theorem restTimelike_inverse_entry_smooth (i j : Ix4) :
    ContDiffOn ℝ ∞ (fun G : RestMetricMatrix=>(G⁻¹) i j) restTimelikeCoefficientDomain :=
  actualMatrix_inverse_coefficient_contDiffOn _ (fun G : RestMetricMatrix=>G)
    (fun a b=>(restMetric_entry_contDiff a b).contDiffOn) (fun _ hG=>hG.1.ne) i j

theorem restTimelike_Schur_entry_smooth (i j : Ix3) :
    ContDiffOn ℝ ∞ (fun G : RestMetricMatrix=>restStationarySchur G i j) restTimelikeCoefficientDomain :=
  (restMetric_entry_contDiff i.succ j.succ).contDiffOn.sub
    (((restMetric_entry_contDiff i.succ 0).contDiffOn.mul
      (restMetric_entry_contDiff 0 j.succ).contDiffOn).div
      (restMetric_entry_contDiff 0 0).contDiffOn (fun _ hG=>hG.2.ne))

#print axioms restTimelikeCoefficientDomain_open
#print axioms restTimelike_volume_smooth
#print axioms restTimelike_inverse_entry_smooth
#print axioms restTimelike_Schur_entry_smooth
end
end EMClassification.Tod3.RestHarmonic