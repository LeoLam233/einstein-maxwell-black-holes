import TOD4_S1_ACTUAL_TEMPORAL_TERMINAL_PHYSICAL_LOCAL_DENSITY_R3
import TOD4_S1_ACTUAL_OPEN_NATIVE_PHASE_FOR_TEMPORAL_PATH_PERTURBATION_R3
import TOD4_S1_ACTUAL_NATIVE_REGULAR_FINITE_ARCS_TO_SAME_PHYSICAL_WORD_R4

open Set Filter Function Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

open Tod4

def actualS1ShiftNativeWrittenPiece {U Q : Set GeodesicState} (a : ActualS1TemporalWrittenPiece U)
    (d : SpaceTimeModel) (P : ∀ t∈Icc (0:ℝ) 1,actualS1TemporalTerminalPair a.x a.v (t,d)∈Q) :
    ActualS1TemporalWrittenPiece Q where
  x := fun t=>a.x t+t • d
  v := fun t=>a.v t+d
  xc := a.xc.add ((continuous_id : Continuous (id : ℝ→ℝ)).smul continuous_const)
  vc := a.vc.add continuous_const
  jet := fun t T=>by
    have J : HasDerivAt (fun r : ℝ=>r • d) d t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const d
    exact (a.jet t T).add J
  phase := P

private theorem actualS1WrittenOpenPhaseDensityAlong
    {Q : Set GeodesicState} (ρ : GeodesicState→ℝ) (D : ContinuousOn ρ Q)
    (a : ActualS1TemporalWrittenPiece Q) :
    ContinuousOn (fun t=>ρ (a.x t,a.v t)) (Icc (0:ℝ) 1) := by
  let z : ℝ→GeodesicState := fun t=>(a.x t,a.v t)
  have zC : ContinuousOn z (Icc (0:ℝ) 1) := (a.xc.prodMk a.vc).continuousOn
  have zP : MapsTo z (Icc (0:ℝ) 1) Q := a.phase
  exact D.comp zC zP

set_option maxHeartbeats 850000 in
def actualS1NativePhysicalPieceOfWrittenOpenPhase
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (ε : ℝ) (p : M) (O : Set M) (a : ActualS1TemporalWrittenPiece (H.actualS1NativeOpenWiderPhysicalPhase V ε p O))
    (D : ContinuousOn (fun z : GeodesicState=>Real.sqrt (H.originalAuxiliaryNullMetric V p z.1 z.2 z.2))
      (H.actualS1NativeOpenWiderPhysicalPhase V ε p O)) :
    ActualS1NativeRegularWiderPiece H V ε O := by
  let Q := H.actualS1NativeOpenWiderPhysicalPhase V ε p O
  let ρ : GeodesicState→ℝ := fun z=>Real.sqrt (H.originalAuxiliaryNullMetric V p z.1 z.2 z.2)
  have density : ContinuousOn (fun t=>ρ (a.x t,a.v t)) (Icc (0:ℝ) 1) :=
    actualS1WrittenOpenPhaseDensityAlong ρ D a
  refine ⟨p,Q,a,?_,?_,density,?_⟩
  · intro t T
    exact ⟨(a.phase t T).1,(a.phase t T).2.1⟩
  · intro t T
    exact (a.phase t T).2.2.1
  · intro t T
    exact (a.phase t T).2.2.2

set_option maxHeartbeats 1500000 in
/-- The last native piece can move its actual endpoint to every
nearby physical event while keeping its original start, same
observer aperture and auxiliary length up to any strict error. -/
theorem ActualS1NativeRegularWiderPiece.actual_last_piece_replace_end_same_start_and_true_length
    {H : ClassificationInput (M:=M) (S:=S)} {V : (x : M)→TVec x} {ε : ℝ} {O : Set M}
    (A : ActualS1NativeRegularWiderPiece H V ε O)
    (Oo : IsOpen O) (KT : ∀ x∈O,H.g x (V x) (V x)<0)
    (VS : ∀ q y,y∈(extChartAt STModel q).target→ContDiffAt ℝ ∞ (writtenTime V q) y)
    (η : ℝ) (η0 : 0<η) :
    ∀ᶠ y in 𝓝 (A.event 1),∃ B : ActualS1NativeRegularWiderPiece H V ε O,
      B.event 0=A.event 0 ∧ B.event 1=y ∧ |B.trueLength-A.trueLength|<η := by
  let e := extChartAt STModel A.p
  let Q := H.actualS1NativeOpenWiderPhysicalPhase V ε A.p O
  let ρ : GeodesicState→ℝ := fun z=>Real.sqrt (H.originalAuxiliaryNullMetric V A.p z.1 z.2 z.2)
  obtain ⟨Qo,ρC⟩ := H.actualS1_true_native_wider_phase_is_open_with_same_length_density V VS ε A.p O Oo KT
  have phase (t : ℝ) (T : t∈Icc (0:ℝ) 1) : (A.a.x t,A.a.v t)∈Q :=
    ⟨(A.inside t T).1,(A.inside t T).2,A.positive t T,(A.future t T).1,(A.future t T).2⟩
  obtain ⟨U,Uo,U₀,Ulim⟩ := Tod4.actualS1_temporal_terminal_same_physical_length_from_local_density
    A.a.x A.a.v A.a.xc A.a.vc Q Qo phase ρ ρC η η0
  have endT : A.a.x 1∈e.target := (A.inside 1 ⟨zero_le_one,le_rfl⟩).1
  have endS : A.event 1∈e.source := e.map_target endT
  have Ew : e (A.event 1)=A.a.x 1 := e.right_inv endT
  have Ec : ContinuousAt e (A.event 1) :=
    (continuousOn_extChartAt A.p).continuousAt ((isOpen_extChartAt_source A.p).mem_nhds endS)
  have D : ∀ᶠ y in 𝓝 (A.event 1),e y-A.a.x 1∈U := by
    apply (Ec.sub continuousAt_const).tendsto.eventually
    change U∈𝓝 (e (A.event 1)-A.a.x 1)
    rw [Ew,sub_self]
    exact Uo.mem_nhds U₀
  filter_upwards [D,(isOpen_extChartAt_source A.p).mem_nhds endS] with y Y YS
  let d := e y-A.a.x 1
  obtain ⟨P,L⟩ := Ulim d Y
  let a := actualS1ShiftNativeWrittenPiece A.a d P
  let B := actualS1NativePhysicalPieceOfWrittenOpenPhase H V ε A.p O a ρC
  refine ⟨B,?_,?_,?_⟩
  · change e.symm (A.a.x 0+0 • d)=e.symm (A.a.x 0)
    rw [zero_smul,add_zero]
  · change e.symm (A.a.x 1+1 • d)=y
    rw [one_smul,show A.a.x 1+d=e y from by dsimp only [d]; abel,e.left_inv YS]
  · change |(∫ t in (0:ℝ)..1,ρ (Tod4.actualS1TemporalTerminalPair A.a.x A.a.v (t,d)))-
      (∫ t in (0:ℝ)..1,ρ (A.a.x t,A.a.v t))|<η
    exact L

end
end EMClassification
#print axioms EMClassification.ActualS1NativeRegularWiderPiece.actual_last_piece_replace_end_same_start_and_true_length
