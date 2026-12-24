import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL
import Mathlib.Tactic.Linarith

/-! All off-diagonal slots of the actual tangential Koszul identity,
from the induced metric derivative in the fixed original cut chart. -/
namespace EMClassification
open Set Function Filter
open scoped ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 3000000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_cut_real_ambient_second_symm (G : Cov2) (j : E→F) (x u v : E)
    (m : MetricConnectionAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x) :
    immersionSecond G j x u v=immersionSecond G j x v u := by
  rw [immersionSecond_apply,immersionSecond_apply,hj.isSymmSndFDerivAt (by simp;decide) u v,
    m.torsion (fderiv ℝ j x u) (fderiv ℝ j x v)]

theorem norm_cut_real_metric_compatibility (G : Cov2) (j : E→F) (x d u v : E)
    (m : MetricConnectionAt G (j x)) (jG : MetricJetAt G (j x))
    (hj : ContDiffAt ℝ (1+1) j x) :
    immersionDM G j x d u v =
      chartB G (j x) (immersionSecond G j x d u) (fderiv ℝ j x v)+
      chartB G (j x) (fderiv ℝ j x u) (immersionSecond G j x d v) := by
  rw [immersionDM_expand jG hj,immersionSecond_apply,immersionSecond_apply]
  rw [←chart_metric_diff_eq jG (m.B.differentiableAt (by decide)),m.compat.self_of_nhds]
  simp only [map_add,add_apply]
  ring

theorem norm_cut_real_tangential_koszul (G : Cov2) (j : E→F) (x d u v : E)
    (m : MetricConnectionAt G (j x)) (jG : MetricJetAt G (j x))
    (hj : ContDiffAt ℝ (1+1) j x) :
    2*chartB G (j x) (fderiv ℝ j x v) (immersionSecond G j x d u) =
      immersionDM G j x d u v+immersionDM G j x u d v-immersionDM G j x v d u := by
  let B := chartB G (j x)
  let J := fderiv ℝ j x
  let D := immersionDM G j x
  let S := immersionSecond G j x
  have Dsum (a b c : E) :
      D a b c=B (S a b) (J c)+B (J b) (S a c) := norm_cut_real_metric_compatibility G j x a b c m jG hj
  have Hs (a b : E) : S a b=S b a := norm_cut_real_ambient_second_symm G j x a b m hj
  have b1 (x y : F) : B x y=B y x := m.symm x y
  change 2*B (J v) (S d u)=D d u v+D u d v-D v d u
  rw [Dsum d u v,Dsum u d v,Dsum v d u,Hs u d,Hs v d,Hs v u,
    b1 (S d v) (J u),b1 (S d u) (J v)]
  ring

end
end EMClassification
#print axioms EMClassification.norm_cut_real_ambient_second_symm
#print axioms EMClassification.norm_cut_real_metric_compatibility
#print axioms EMClassification.norm_cut_real_tangential_koszul
