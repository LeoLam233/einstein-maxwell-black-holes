import C30RTod5TheOwnSignedReflectionAndTrueCoordinateChangesCarryTheSameFourTensorR2
import C30RTod5TheSamePhysicalFillingRetainsBothOriginalChartsAndAllStationaryTimesR4
import C30RTod5TheGenuineSignedTerminalChangeCarriesItsOwnPhysicalCappedTubeR2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_INDUCED_POSITIVITY_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {B E I T J L : Type*} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : B→ℝ} {S : Set ℝ}

def c30rTod5TrueWrittenTubeColumns (P : (ℝ×E)≃L[ℝ]SpaceModel) (u : SpaceTimeModel) : ℝ×ℝ×E :=
  ((actualAxisRepack u).1,P.symm (actualAxisRepack u).2)



theorem ActualFillingOriginalInteriorAndTerminalCharts.repacked_same_core_has_identity_reflection_matrix
    (D : ActualFillingOriginalInteriorAndTerminalCharts d I T E)
    (P : (ℝ×E)≃L[ℝ]SpaceModel) (b : Bool) (i : I) :
    (D.repackedNativeReflection P).physicalBlock (.inl (b,i))=1 := by
  let R := D.repackedNativeReflection P
  have A : (R.frame (.inl (b,i))).toContinuousLinearMap=ContinuousLinearMap.id ℝ SpaceModel := by
    apply ContinuousLinearMap.ext
    intro x
    change P (P.symm x)=x
    exact P.apply_symm_apply x
  unfold C30RTod5NativeReflectionReads.physicalBlock
  rw [A,c30rTod5_true_transfer_identity,actualFilling_stationary_block_one]

/-- Constant-on-a-band or even positive radius in the model affects
only its coefficients. This equality tests both legs of the real
four-tensor. It includes the flat outer model and the two different
inner models, retaining their native tangential stationary drift. -/
theorem ActualFillingOriginalInteriorAndTerminalCharts.one_same_tube_tensor_in_a_true_signed_chart_has_the_actual_reflection_congruence
    (D : ActualFillingOriginalInteriorAndTerminalCharts d I T E)
    (P : (ℝ×E)≃L[ℝ]SpaceModel) (j : T)
    (a r : ℝ) (γ : E→L[ℝ]E→L[ℝ]ℝ) (Z : E) (G G' : Matrix Ix4 Ix4 ℝ)
    (g : ∀ u v,actualFillingPair4 G u v=c30rTod5StationaryPhysicalCappedTube a r γ Z
      (c30rTod5TrueWrittenTubeColumns P u) (c30rTod5TrueWrittenTubeColumns P v))
    (g' : ∀ u v,actualFillingPair4 G' u v=c30rTod5StationaryPhysicalCappedTube a r γ Z
      (c30rTod5TrueWrittenTubeColumns P u) (c30rTod5TrueWrittenTubeColumns P v)) :
    let M := (D.repackedNativeReflection P).physicalBlock (.inr j)
    G=M.transpose*G'*M := by
  intro M
  let R := D.repackedNativeReflection P
  let L := R.frame (.inr j)
  have ax (u : SpaceTimeModel) : c30rTod5TrueWrittenTubeColumns P (actualFillingHeightMatrixApply M u)=
      let w := c30rTod5TrueWrittenTubeColumns P u
      (w.1,-w.2.1,w.2.2) := by
    unfold c30rTod5TrueWrittenTubeColumns
    have A := c30rTod5_true_stationary_matrix_keeps_time_and_moves_only_the_native_spatial_columns L.toContinuousLinearMap u
    change actualAxisRepack (actualFillingHeightMatrixApply M u)=_ at A
    rw [A]
    change ((actualAxisRepack u).1,P.symm (P (c30rTod5WrittenReflectionEquiv
      (.inr j : ActualFillingWrittenDoubleIndex I T) (P.symm (actualAxisRepack u).2))))=_
    rw [P.symm_apply_apply]
    rfl
  ext i k
  rw [←c30rTod5_true_written_pair_on_basis_columns G i k,
    ←c30rTod5_true_written_pair_on_basis_columns (M.transpose*G'*M) i k,
    actualFilling_matrix_pair_same_congruence,g,g',ax,ax]
  unfold c30rTod5StationaryPhysicalCappedTube
  dsimp only
  ring

namespace C30RTod5PhysicalRawAndModelSource

theorem actual_physical_filling_reads_its_written_home
    {C : ActualPhysicalDoubleChartCover d I SpaceModel}
    (W : C30RTod5PhysicalRawAndModelSource C S J L)
    (s : ℝ) (hs : s∈S) (j : J) (x : ActualFillingDouble d) (X : x∈W.room j) :
    W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home j) (C.chart (W.home j) x)=
      W.tensor j s (C.chart (W.home j) x) := by
  let h := C.chart (W.home j)
  have V : x∈h.source := W.atHome j X
  exact (W.signedPhysicalSeed.wholeGenuineFamily.reads_actual_open_piece j hs (h.map_source V)
    (show h.symm (h x)∈W.room j by rw [h.left_inv V]; exact X)).trans (W.trueTensorInItsOwnHome j s x X)

end C30RTod5PhysicalRawAndModelSource

/-- The real reflection proof uses two physical cases. Off the join
there are literally the same raw and model data and same cutoff on the
two written copies. In a signed join room there is only its actual
constant or even model; no reflection assumption is made about the
finished tensor. -/
theorem c30rTod5_the_actual_duplicated_raw_switches_and_model_plateaux_pay_the_physical_reflection
    (D : ActualFillingOriginalInteriorAndTerminalCharts d I T E) (P : (ℝ×E)≃L[ℝ]SpaceModel)
    (W : C30RTod5PhysicalRawAndModelSource (D.closedWrittenDoubleCover.repackNative P) S J L)
    (s : ℝ) (hs : s∈S)
    (ready : let C := D.closedWrittenDoubleCover.repackNative P
      let η := actualFillingDoubleReflect d
      ∀ x : ActualFillingDouble d,
      (∃ (b : Bool) (i : I) (j k : J),x∈W.room j ∧ η x∈W.room k ∧
        W.home j=.inl (b,i) ∧ W.home k=.inl (!b,i) ∧ W.kind j=W.kind k ∧
        let y := C.chart (W.home j) x
        let z := C.chart (W.home k) (η x)
        W.cut j y=W.cut k z ∧
        ((W.kind j).hasRaw→W.G j s y=W.G k s z) ∧
        (∀ l,(W.kind j).modelLabel=some l→W.M j s y=W.M k s z)) ∨
      (∃ (t : T) (j : J) (l : L),x∈W.room j ∧ η x∈W.room j ∧
        W.home j=.inr t ∧ W.kind j=.cap l ∧
        ∃ (a r : ℝ) (γ : E→L[ℝ]E→L[ℝ]ℝ) (Z : E),
        ∀ u v,
          let G := W.M j s (C.chart (W.home j) x)
          let G' := W.M j s (C.chart (W.home j) (η x))
          let h := c30rTod5StationaryPhysicalCappedTube a r γ Z
            (c30rTod5TrueWrittenTubeColumns P u) (c30rTod5TrueWrittenTubeColumns P v)
          actualFillingPair4 G u v=h ∧ actualFillingPair4 G' u v=h)) :
    let C := D.closedWrittenDoubleCover.repackNative P
    let η := actualFillingDoubleReflect d
    let R := D.repackedNativeReflection P
    let F := W.signedPhysicalSeed.wholeGenuineFamily
    ∀ x : ActualFillingDouble d,∃ i,x∈(C.chart i).source ∧
      F.actualTensor s i (C.chart i x)=
        (R.physicalBlock i).transpose*F.actualTensor s (R.other i) (C.chart (R.other i) (η x))*R.physicalBlock i := by
  intro C η R F x
  rcases ready x with ⟨b,i,j,k,X,Y,hj,hk,K,Cut,G,M⟩|⟨t,j,l,X,Y,hj,K,a,r,γ,Z,H⟩
  · let m : ActualFillingWrittenDoubleIndex I T := .inl (b,i)
    have U : x∈(C.chart m).source := by
      have At : x∈(C.chart (W.home j)).source := W.atHome j X
      simpa only [m,hj] using At
    have read1 := W.actual_physical_filling_reads_its_written_home s hs j x X
    have read2 := W.actual_physical_filling_reads_its_written_home s hs k (η x) Y
    have re : W.home k=R.other (W.home j) := by rw [hj,hk]; rfl
    have equal : W.tensor j s (C.chart (W.home j) x)=W.tensor k s (C.chart (W.home k) (η x)) := by
      cases K' : W.kind j with
      | original =>
        have K'' : W.kind k=.original := K.symm.trans K'
        have A : (W.kind j).hasRaw := by rw [K']; trivial
        simpa only [C30RTod5PhysicalRawAndModelSource.tensor,K',K''] using G A
      | switch l =>
        have K'' : W.kind k=.switch l := K.symm.trans K'
        have A : (W.kind j).hasRaw := by rw [K']; trivial
        have B : (W.kind j).modelLabel=some l := by rw [K']; rfl
        simp only [C30RTod5PhysicalRawAndModelSource.tensor,K',K'']
        have eG : W.G j s (C.chart (W.home j) x)=W.G k s (C.chart (W.home k) (η x)) := G A
        have eM : W.M j s (C.chart (W.home j) x)=W.M k s (C.chart (W.home k) (η x)) := M l B
        have eC : W.cut j (C.chart (W.home j) x)=W.cut k (C.chart (W.home k) (η x)) := Cut
        rw [eG,eM,eC]
      | cap l =>
        have K'' : W.kind k=.cap l := K.symm.trans K'
        have B : (W.kind j).modelLabel=some l := by rw [K']; rfl
        simpa only [C30RTod5PhysicalRawAndModelSource.tensor,K',K''] using M l B
    refine ⟨m,U,?_⟩
    have Fread := read1.trans (equal.trans read2.symm)
    rw [re,hj] at Fread
    rw [D.repacked_same_core_has_identity_reflection_matrix P b i,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
    exact Fread
  · let m : ActualFillingWrittenDoubleIndex I T := .inr t
    have U : x∈(C.chart m).source := by
      have At : x∈(C.chart (W.home j)).source := W.atHome j X
      simpa only [m,hj] using At
    let G := W.M j s (C.chart (W.home j) x)
    let G' := W.M j s (C.chart (W.home j) (η x))
    have Pm : G=(R.physicalBlock m).transpose*G'*R.physicalBlock m :=
      D.one_same_tube_tensor_in_a_true_signed_chart_has_the_actual_reflection_congruence P t a r γ Z G G'
        (fun u v=>(H u v).1) (fun u v=>(H u v).2)
    have read1 : F.actualTensor s m (C.chart m x)=G := by
      have z := W.actual_physical_filling_reads_its_written_home s hs j x X
      rw [C30RTod5PhysicalRawAndModelSource.tensor,K] at z
      change F.actualTensor s (W.home j) (C.chart (W.home j) x)=G at z
      rwa [hj] at z
    have read2 : F.actualTensor s (R.other m) (C.chart (R.other m) (η x))=G' := by
      have z := W.actual_physical_filling_reads_its_written_home s hs j (η x) Y
      rw [C30RTod5PhysicalRawAndModelSource.tensor,K] at z
      change F.actualTensor s (W.home j) (C.chart (W.home j) (η x))=G' at z
      rwa [hj] at z
    exact ⟨m,U,by rw [read1,read2]; exact Pm⟩

#print axioms ActualFillingOriginalInteriorAndTerminalCharts.one_same_tube_tensor_in_a_true_signed_chart_has_the_actual_reflection_congruence
#print axioms c30rTod5_the_actual_duplicated_raw_switches_and_model_plateaux_pay_the_physical_reflection
end
end EMClassification.Tod4
