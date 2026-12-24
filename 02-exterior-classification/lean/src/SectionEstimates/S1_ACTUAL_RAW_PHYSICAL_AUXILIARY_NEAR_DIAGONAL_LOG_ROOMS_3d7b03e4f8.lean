import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_AUXILIARY_LOG_IS_SMOOTH_ON_A_WHOLE_OPEN_NEAR_DIAGONAL_PAIR_ROOM_R4
import TOD4_S1_ACTUAL_AUXILIARY_GEODESIC_PHASE_RECHART_AND_SPRAY_R3
import TOD4_S1_ACTUAL_ORIGINAL_NATIVE_COVER_FOR_ONE_AUXILIARY_SMOOTHER_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- A real native near-diagonal logarithm of the same auxiliary
positive metric constructed from the original observer. -/
structure ActualS1AuxiliaryLogRoom
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y) (O : Set M) (p : M) where
  A : ActualChartIVP (H.actualS1AuxiliaryWrittenMetric V p) (actualS1AuxiliaryNativeTube p O) (extChartAt STModel p p)
  AS : ∀ z∈A.U,ContDiffAt ℝ ∞ A.sol z
  E : OpenPartialHomeomorph GeodesicState GeodesicState
  er : ∀ z,E z=(z.1,A.exp z)
  W : Set GeodesicState
  Wo : IsOpen W
  WT : W⊆E.target
  WS : ContDiffOn ℝ ∞ E.symm W
  read : ∀ z∈W,E.symm z∈E.source∩A.domain ∧ (E.symm z).1=z.1∧A.exp (E.symm z)=z.2
  U : Set SpaceTimeModel
  Uo : IsOpen U
  center : extChartAt STModel p p∈U
  zero : ∀ z∈U,(z,z)∈W∧E.symm (z,z)=(z,0)

namespace ActualS1AuxiliaryLogRoom
variable {H : ClassificationInput (M:=M) (S:=S)}
  {V : (y : M)→TVec y} {O : Set M} {p : M}

/-- Its actual physical base and near-diagonal pair sets; both
coordinates of each pair are faithfully in the original native chart. -/
def base (R : ActualS1AuxiliaryLogRoom H V O p) : Set M :=
  (extChartAt STModel p).source∩(extChartAt STModel p) ⁻¹' R.U

def pair (R : ActualS1AuxiliaryLogRoom H V O p) : Set (M×M) :=
  let e := extChartAt STModel p
  (e.source×ˢe.source)∩(fun x : M×M=>(e x.1,e x.2)) ⁻¹' R.W

def vector (R : ActualS1AuxiliaryLogRoom H V O p) (x y : M) : TVec x :=
  let e := extChartAt STModel p
  chartBackward p x (R.E.symm (e x,e y)).2

theorem base_open (R : ActualS1AuxiliaryLogRoom H V O p) : IsOpen R.base :=
  (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) R.Uo

theorem pair_open (R : ActualS1AuxiliaryLogRoom H V O p) : IsOpen R.pair := by
  let e := extChartAt STModel p
  have c : ContinuousOn (fun xy : M×M=>(e xy.1,e xy.2)) (e.source×ˢe.source) :=
    ((continuousOn_extChartAt p).comp continuous_fst.continuousOn (fun _ X=>X.1)).prodMk
      ((continuousOn_extChartAt p).comp continuous_snd.continuousOn (fun _ X=>X.2))
  exact c.isOpen_inter_preimage ((isOpen_extChartAt_source p).prod (isOpen_extChartAt_source p)) R.Wo

theorem diag (R : ActualS1AuxiliaryLogRoom H V O p) (x : M) (X : x∈R.base) :
    (x,x)∈R.pair := ⟨⟨X.1,X.1⟩,(R.zero _ X.2).1⟩

theorem true_endpoint (R : ActualS1AuxiliaryLogRoom H V O p) (x y : M) (X : (x,y)∈R.pair) :
    let e := extChartAt STModel p
    (e x,chartForward p x (R.vector x y))∈R.A.domain ∧
      e.symm (R.A.exp (e x,chartForward p x (R.vector x y)))=y := by
  intro e
  let z := (e x,e y)
  have B := R.read z X.2
  let v := (R.E.symm z).2
  have P : R.E.symm z=(e x,v) := Prod.ext B.2.1 rfl
  have C : chartForward p x (R.vector x y)=v := chartForward_backward p x X.1.1 v
  rw [C,←P,B.2.2]
  exact ⟨B.1.2,e.left_inv X.1.2⟩

end ActualS1AuxiliaryLogRoom

set_option maxHeartbeats 1800000 in
/-- Build the native Log from the original positive auxiliary
metric and its actual smooth geodesic IVP, not an externally
supplied close-pair displacement. -/
theorem ClassificationInput.actualS1_original_auxiliary_observer_produces_a_true_near_diagonal_native_log_room
    (H : ClassificationInput (M:=M) (S:=S)) (V : (y : M)→TVec y)
    (O : Set M) (Oo : IsOpen O) (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ j z,z∈(extChartAt STModel j).target→ContDiffAt ℝ ∞ (writtenTime V j) z)
    (p : M) (P : p∈O) :
    Nonempty (ActualS1AuxiliaryLogRoom H V O p) := by
  let e := extChartAt STModel p
  have Q : e p∈actualS1AuxiliaryNativeTube p O := ⟨e.map_source (mem_extChartAt_source _),by
    change e.symm (e p)∈O
    rwa [e.left_inv (mem_extChartAt_source _)]⟩
  obtain ⟨To,s,reg,_,_⟩ := H.actualS1_auxiliary_written_metric_has_native_regular_connection V p O Oo KT VS
  obtain ⟨A,AS⟩ := actualS1_auxiliary_written_Exp_produces_original_smooth_IVP
    (H.actualS1AuxiliaryWrittenMetric V p) (actualS1AuxiliaryNativeTube p O) To (e p) Q s
    (fun x X=>(reg x X).2.1)
  obtain ⟨E,W,U,Er,Wo,_,WT,WS,read,Uo,Z,zero⟩ :=
    actualS1_same_native_auxiliary_Exp_has_smooth_local_Log_on_an_open_pair_room A AS
      (H.actualS1_positive_auxiliary_written_spray_is_regular V O Oo KT VS p)
  exact ⟨⟨A,AS,E,Er,W,Wo,WT,WS,read,U,Uo,Z,zero⟩⟩

end
end EMClassification
#print axioms EMClassification.ActualS1AuxiliaryLogRoom.true_endpoint
#print axioms EMClassification.ClassificationInput.actualS1_original_auxiliary_observer_produces_a_true_near_diagonal_native_log_room
