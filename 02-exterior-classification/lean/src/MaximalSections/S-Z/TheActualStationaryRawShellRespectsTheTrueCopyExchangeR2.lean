import C30RTod5TheGeneratedPhysicalFillingAutomaticallyRetainsBothOriginalGraphSourcesR3
import C30RTod5TheTwoIdenticalOriginalCopiesAndTheActualModelPlateauxGiveTheSameReflectionR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}
variable {K : Set (C30RBase H)} {d : K→ℝ} {E T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unmodified sharp tensor in an actual signed shell transforms
by the true physical radial reflection. The opposite copy reads
the very same original tensor in the opposite native original
chart (its old spatial derivative is the identity), then its
true four columns are re-expressed in the reflected terminal
chart. This covers the actual interpolation region, not just
the pure constant plateau near a join. -/
theorem c30rTod5_on_the_real_opposite_copy_the_raw_switch_has_exactly_the_true_reflecting_four_columns
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E)
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (p : C30RBase H) (b : Bool)
    (i : C30RTod5SignedFillIndex H T) (x : ActualFillingDouble d) (s : ℝ) :
    let C := A.closedWrittenDoubleCover.repackNative L
    let R := A.repackedNativeReflection L
    let η := actualFillingDoubleReflect d
    x∈(C.chart i).source→x∈(C.chart (.inl (b,p))).source→
    c30rTod5RawFromOneActualOriginalHome D Q C i b p s (C.chart i x)=
      (R.physicalBlock i).transpose*
        c30rTod5RawFromOneActualOriginalHome D Q C (R.other i) (!b) p s (C.chart (R.other i) (η x))*
          R.physicalBlock i := by
  intro C R η iX xO
  let o : C30RTod5SignedFillIndex H T := .inl (b,p)
  let o' : C30RTod5SignedFillIndex H T := .inl (!b,p)
  let P := actualFillingStationaryBlock
    (actualSpatialJacobian (C.trueTransition i o) (C.chart i x))
  let P' := actualFillingStationaryBlock
    (actualSpatialJacobian (C.trueTransition (R.other i) o') (C.chart (R.other i) (η x)))
  let E := R.physicalBlock i
  have Hc : R.other o=o' := rfl
  obtain ⟨I',_⟩ := R.reader i x iX
  obtain ⟨O',L'⟩ := R.reader o x xO
  have base : C.chart o' (η x)=C.chart o x := by
    change L (A.writtenDoubleChart o' (η x))=L (A.writtenDoubleChart o x)
    apply congrArg L
    have g := A.original_reflection_reads_its_own_exact_chart_column o x (by
      have X := xO
      change x∈(A.closedWrittenDoubleCover.repackNativeChart L o).source at X
      rwa [A.closedWrittenDoubleCover.repackNativeChart_source L o] at X)
    exact g.2
  have Eo : R.physicalBlock o=1 :=
    A.repacked_same_core_has_identity_reflection_matrix L b p
  have commute : P'*E=P := by
    have g := R.true_reflected_transition_square i o x iX xO
    simpa only [Eo,Matrix.one_mul,Hc,E,P,P'] using g
  have before := (C.true_transition_reads_the_same_point i o x iX xO).2
  have after := (C.true_transition_reads_the_same_point (R.other i) o' (η x) I' (Hc ▸ O')).2
  let G := c30rGSharpFromOriginal D Q p s (actualAxisRepack.symm (0,C.chart o x))
  change P.transpose*c30rGSharpFromOriginal D Q p s
    (actualAxisRepack.symm (0,C.trueTransition i o (C.chart i x)))*P=
      E.transpose*(P'.transpose*c30rGSharpFromOriginal D Q p s
        (actualAxisRepack.symm (0,C.trueTransition (R.other i) o' (C.chart (R.other i) (η x))))*P')*E
  rw [before,after,base]
  change P.transpose*G*P=E.transpose*(P'.transpose*G*P')*E
  rw [←commute,Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

namespace C30RTod5ActualSameTruncationShellRoster

variable {X E' I T' N : Type*} [TopologicalSpace X] [Fintype N]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] {k : X→ℝ}
variable {A : ActualFillingOriginalInteriorAndTerminalCharts k I T' E'} {L : (ℝ×E')≃L[ℝ]SpaceModel}

/-- The true mirrored room keeps its terminal chart and label. Only
the remembered old positive-distance copy changes. At the join
the cap room is its own reflected room. -/
def reflectedRoom : C30RTod5ActualFillRoomIndex I T'→C30RTod5ActualFillRoomIndex I T'
  | .original (b,i) => .original (!b,i)
  | .switch t (b,i) => .switch t (!b,i)
  | .cap t => .cap t

theorem reflectedRoom_covers_the_actual_opposite_copy
    (W : C30RTod5ActualSameTruncationShellRoster A L N)
    (j : C30RTod5ActualFillRoomIndex I T') (x : ActualFillingDouble k)
    (X : x∈W.physicalRoom j) :
    actualFillingDoubleReflect k x∈W.physicalRoom (reflectedRoom j) := by
  let R := A.repackedNativeReflection L
  cases j with
  | original a =>
    rcases a with ⟨b,i⟩
    exact ⟨(R.reader (.inl (b,i)) x X.1).1,X.2⟩
  | switch t a =>
    rcases a with ⟨b,i⟩
    exact ⟨(R.reader (.inr t) x X.1).1,(R.reader (.inl (b,i)) x X.2.1).1,X.2.2⟩
  | cap t => exact ⟨(R.reader (.inr t) x X.1).1,X.2⟩

end C30RTod5ActualSameTruncationShellRoster

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_on_the_real_opposite_copy_the_raw_switch_has_exactly_the_true_reflecting_four_columns
#print axioms EMClassification.Tod4.C30RTod5ActualSameTruncationShellRoster.reflectedRoom_covers_the_actual_opposite_copy
