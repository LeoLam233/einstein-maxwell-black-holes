import TOD4_ORIGINAL_KILLING_COVECTOR
import TOD4_CORRECTED_KILLING_FORMS_R2

/-! Closure of the unstarred original Killing two-form follows
from the actual C² original covector, with all slots in the same
physical chart. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Manifold Topology BigOperators ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem originalKillingOne_actual_twoJ
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) (i : Ix4) :
    ContDiffAt ℝ 2 (fun y => writtenKillingOne (coordTensor H.g p) (writtenGenerator H.flow p) y i) x := by
  let G := coordTensor H.g p
  let V := writtenGenerator H.flow p
  have hV : ContDiffAt ℝ 2 V x := (H.norm_original_true_written_killing p hx).1
  have hg (a b : Ix4) : ContDiffAt ℝ 2 (fun y => G y a b) x :=
    ((actualWrittenMetric_coefficient_contDiffOn H.g H.g_smooth p a b).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hx)).of_le (by simp)
  have hA (a : Ix4) : ContDiffAt ℝ 2 (fun y => V y a) x :=
    (axisRead a).contDiff.contDiffAt.comp x hV
  have hCoeff : (fun y => writtenKillingOne G V y i) =
      fun y => ∑ a : Ix4, ∑ b : Ix4, G y a b * (V y a*(eAxis i) b) := by
    funext y
    exact chartB_eval G y (V y) (eAxis i)
  change ContDiffAt ℝ 2 (fun y => writtenKillingOne G V y i) x
  rw [hCoeff]
  exact ContDiffAt.sum (fun a _ =>
    ContDiffAt.sum (fun b _ => (hg a b).mul ((hA a).mul contDiffAt_const)))

theorem originalWrittenKillingTwo_closed
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceTimeModel)
    (hx : x ∈ (extChartAt STModel p).target) (i j k : Ix4) :
    exteriorDerivative (writtenKillingTwo (coordTensor H.g p) (writtenGenerator H.flow p)) x i j k = 0 :=
  exteriorDerivative_dOne _ _ (originalKillingOne_actual_twoJ H p x hx) i j k

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.originalKillingOne_actual_twoJ
#print axioms EMClassification.Tod4.originalWrittenKillingTwo_closed
