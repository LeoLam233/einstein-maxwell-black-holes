import C30RLead14CompactControl
import TOD4_TOD5_GRAPH_ACTUAL_ONE_REGULAR_TILTED_EVENT_PAYS_A_FIXED_CONVEX_COMPACT_PRESSURE_CHAMBER_FOR_ALL_NEARBY_ORIGINAL_METRICS_AND_GRAPH_CHORDS_R3

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem c30rLead14_chart_pair_as_one_actual_matrix_action
    (G : Cov2) (x u v : SpaceTimeModel) :
    chartB G x u v=∑ i : Ix4,u i*((G x).mulVec (fun j=>v j)) i := by
  rw [chartB_eval]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The dual spatial screen of a timelike tilted vertical is
nonnegative. It is evaluated in the **same** inverse written metric;
no independent elliptic-screen assumption is used. -/
theorem c30rLead14_inverse_spatial_screen_from_the_original_timelike_axis
    (G : Cov2) (U : Set SpaceTimeModel) (V : SpaceTimeModel→SpaceTimeModel)
    (C : ChartCone G U V) (x : SpaceTimeModel) (X : x∈U)
    (N : IsUnit (G x).det) (T : chartB G x (eAxis 0) (eAxis 0) < 0)
    (a : SpaceTimeModel) (A : a 0=0) :
    0≤chartB (fun _=>(G x)⁻¹) 0 a a := by
  let M := G x
  let b : SpaceTimeModel := WithLp.toLp 2 (M⁻¹.mulVec (fun j=>a j))
  have R : M.mulVec (fun j=>b j) = (fun j=>a j) := by
    change M.mulVec (M⁻¹.mulVec (fun j=>a j))=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M N,Matrix.one_mulVec]
  have E : chartB G x (eAxis 0) b=0 := by
    rw [c30rLead14_chart_pair_as_one_actual_matrix_action,R]
    simp only [eAxis,PiLp.toLp_apply]
    simp [A]
  have ne : eAxis (0:Ix4)≠0 := by
    intro z
    rw [z,map_zero] at T
    exact (lt_irrefl _ T)
  have Q : chartB (fun _=>(G x)⁻¹) 0 a a = chartB G x b b := by
    rw [c30rLead14_chart_pair_as_one_actual_matrix_action,c30rLead14_chart_pair_as_one_actual_matrix_action,R]
    apply Finset.sum_congr rfl
    intro i _
    change a i*b i=b i*a i
    ring
  rw [Q]
  exact C.perp x X _ _ ne T.le E

set_option maxHeartbeats 0 in
/-- An original regular tilted Lorentz room and its one genuine timelike
direction generate a single compact convex pressure chamber for the
nearby metric parameters. All actual nearby admissible regraphs enter
it using their original pressure bound and coordinate slope cap. -/
theorem c30rLead14_true_tilted_lorentz_cone_supplies_the_parameter_pressure_chamber
    (G : ℝ→Cov2) (U : Set (ℝ×SpaceTimeModel)) (Uo : IsOpen U)
    (smooth : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) U)
    (det : ∀ z∈U,(G z.1 z.2).det<0)
    (s t : ℝ) (x : SpaceModel) (X : (s,actualAxisRepack.symm (t,x))∈U)
    (sym : (G s (actualAxisRepack.symm (t,x))).transpose = G s (actualAxisRepack.symm (t,x)))
    (V : SpaceTimeModel → SpaceTimeModel) (C : ChartCone (G s) ((fun y=>(s,y)) ⁻¹' U) V)
    (T : chartB (G s) (actualAxisRepack.symm (t,x)) (eAxis 0) (eAxis 0)<0)
    (m M : ℝ) (m0 : 0<m) :
    ∃ (r : ℝ) (K : Set ActualGraphFullJet) (O : Opens ActualGraphParameterJet),0<r∧
      IsCompact K∧Convex ℝ K∧MapsTo actualGraphNativeFullJetParameterEvent O U∧
      (∀ z∈O,0<actualGraphNativeFullJetPressure (G z.1) z.2)∧closedBall s r×ˢK⊆O∧
      (∀ q∈closedBall s r,∀ a∈K,m/4≤actualGraphNativeFullJetPressure (G q) a)∧
      ∀ q∈closedBall s r,∀ y∈closedBall x r,∀ z∈closedBall t r,∀ p∈closedBall (0:SpaceModel) M,
        m≤actualGraphNativeFullJetPressure (G q) (y,z,p)→(y,z,p)∈K := by
  let z := actualAxisRepack.symm (t,x)
  have N : IsUnit (G s z).det := isUnit_iff_ne_zero.mpr (det _ X).ne
  have screen (a : SpaceTimeModel) (A : a 0=0) :
      0≤chartB (fun _=>(G s z)⁻¹) 0 a a :=
    c30rLead14_inverse_spatial_screen_from_the_original_timelike_axis (G s) _ V C z X N T a A
  exact actualGraph_one_real_tilted_pressure_margin_pays_one_convex_compact_first_jet_chamber_for_every_nearby_parameter
    G U Uo smooth det s t x X sym screen m M m0

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_inverse_spatial_screen_from_the_original_timelike_axis
#print axioms EMClassification.Tod4.c30rLead14_true_tilted_lorentz_cone_supplies_the_parameter_pressure_chamber
