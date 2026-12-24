import TOD4_S1_ACTUAL_ORIGINAL_FROZEN_CLOCK_ROOM_RECEIPT
import TOD4_S1_ACTUAL_TEMPORAL_WIDENED_OBSERVER_CONES_R4

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The actual native phase domain for terminal variation, with the
real physical image and both strict cone inequalities. -/
def ClassificationInput.actualS1NativeOpenWiderPhysicalPhase
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (ε : ℝ) (p : M) (O : Set M) :
    Set GeodesicState :=
  {z | z.1∈(extChartAt STModel p).target ∧ (extChartAt STModel p).symm z.1∈O ∧
    0<H.originalAuxiliaryNullMetric V p z.1 z.2 z.2 ∧
    let G := Tod4.actualS1WidenedObserverConeForm (chartB (coordTensor H.g p) z.1) (writtenTime V p z.1) ε
    G z.2 z.2<0 ∧ G z.2 (writtenTime V p z.1)<0}

set_option maxHeartbeats 1100000 in
theorem ClassificationInput.actualS1_true_native_wider_phase_is_open_with_same_length_density
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (VS : ∀ q y,y∈(extChartAt STModel q).target→ContDiffAt ℝ ∞ (writtenTime V q) y)
    (ε : ℝ) (p : M) (O : Set M) (Oo : IsOpen O) (T : ∀ x∈O,H.g x (V x) (V x)<0) :
    let Q := H.actualS1NativeOpenWiderPhysicalPhase V ε p O
    IsOpen Q ∧ ContinuousOn (fun z=>Real.sqrt (H.originalAuxiliaryNullMetric V p z.1 z.2 z.2)) Q := by
  intro Q
  let e := extChartAt STModel p
  let U := e.target∩e.symm ⁻¹' O
  have Uo : IsOpen U := (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) Oo
  let B := chartB (coordTensor H.g p)
  let W := writtenTime V p
  let A := H.originalAuxiliaryNullMetric V p
  let G := fun y=>Tod4.actualS1WidenedObserverConeForm (B y) (W y) ε
  have BS : ContDiffOn ℝ ∞ B e.target := actualChartB_smooth H.g H.g_smooth p
  have WS : ContinuousOn W U := fun y Y=>(VS p y Y.1).continuousAt.continuousWithinAt
  have At (y : SpaceTimeModel) (Y : y∈U) : B y (W y) (W y)<0 := by
    let x := e.symm y
    have xS : x∈e.source := e.map_target Y.1
    have wx : W y=chartForward p x (V x) := rfl
    rw [wx]
    change chartB (coordTensor H.g p) y (chartForward p x (V x)) (chartForward p x (V x))<0
    rw [←e.right_inv Y.1]
    exact (H.chartPair p xS (V x) (V x)).trans_lt (T x Y.2)
  have AC : ContinuousOn A U := fun y Y=>
    (horizon_auxiliary_observer_form_smooth_at B W y
      (BS.contDiffAt ((isOpen_extChartAt_target p).mem_nhds Y.1)) (VS p y Y.1) (At y Y).ne).continuousAt.continuousWithinAt
  have BC : ContinuousOn B U := BS.continuousOn.mono inter_subset_left
  let U' := U×ˢ(univ : Set SpaceTimeModel)
  have U'o : IsOpen U' := Uo.prod isOpen_univ
  have pU : MapsTo Prod.fst U' U := fun _ P=>P.1
  let q := fun z : GeodesicState=>A z.1 z.2 z.2
  let L := fun z : GeodesicState=>G z.1 z.2 z.2
  let N := fun z : GeodesicState=>G z.1 z.2 (W z.1)
  have qC : ContinuousOn q U' :=
    (((AC.comp continuous_fst.continuousOn pU).clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn)
  have B' := (BC.comp continuous_fst.continuousOn pU).clm_apply continuous_snd.continuousOn
  have A' := (AC.comp continuous_fst.continuousOn pU).clm_apply continuous_snd.continuousOn
  have W' := WS.comp continuous_fst.continuousOn pU
  have LC : ContinuousOn L U' := by
    change ContinuousOn (fun z : GeodesicState=>B z.1 z.2 z.2 - ε*A z.1 z.2 z.2) U'
    exact (B'.clm_apply continuous_snd.continuousOn).sub
      (continuousOn_const.mul (A'.clm_apply continuous_snd.continuousOn))
  have NC : ContinuousOn N U' := by
    change ContinuousOn (fun z : GeodesicState=>B z.1 z.2 (W z.1) - ε*A z.1 z.2 (W z.1)) U'
    exact (B'.clm_apply W').sub (continuousOn_const.mul (A'.clm_apply W'))
  have eq : Q=(U'∩q ⁻¹' Ioi 0)∩(U'∩L ⁻¹' Iio 0)∩(U'∩N ⁻¹' Iio 0) := by
    ext z
    simp only [Q,actualS1NativeOpenWiderPhysicalPhase,U',U,q,L,N,G,e,B,W,A,mem_inter_iff,mem_preimage,
      mem_Iio,mem_Ioi,mem_prod,mem_univ,and_true,mem_ofPred_eq]
    tauto
  refine ⟨?_,?_⟩
  · rw [eq]
    exact ((qC.isOpen_inter_preimage U'o isOpen_Ioi).inter (LC.isOpen_inter_preimage U'o isOpen_Iio)).inter
      (NC.isOpen_inter_preimage U'o isOpen_Iio)
  · exact Real.continuous_sqrt.comp_continuousOn (qC.mono (fun z Z=>⟨⟨Z.1,Z.2.1⟩,mem_univ _⟩))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_native_wider_phase_is_open_with_same_length_density
