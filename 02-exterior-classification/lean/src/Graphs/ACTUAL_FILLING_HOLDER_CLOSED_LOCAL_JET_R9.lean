import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_FTC_TEST_CLM_R5
import TOD4_GRAPH_ACTUAL_FILLING_WRITTEN_CUBE_GRADIENT_R2

/-! The large C^{2,α} chart jet is closed by exact axis-segment
FTC. It contains every original C^{2,α} chart jet, not only the
closure of smooth ones in that full Hölder norm. -/
namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap TopologicalSpace
open scoped Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1300000

structure ActualFillingHolderAxisSegment (S : Set SpaceModel) where
  center : SpaceModel
  axis : Ix3
  left : ℝ
  right : ℝ
  path : ℝ→S
  pathContinuous : Continuous path
  reads : ∀ t∈uIcc left right,(path t).val=center+t • endUnitAxis axis

abbrev ActualFillingHolderTriple (H : Type*) := H×(H×H)

def actualFillingHolderTripleProjection {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (i : Ix3) : ActualFillingHolderTriple H→L[ℝ]H :=
  if i=0 then ContinuousLinearMap.fst ℝ H (H×H)
  else if i=1 then (ContinuousLinearMap.fst ℝ H H).comp (ContinuousLinearMap.snd ℝ H (H×H))
  else (ContinuousLinearMap.snd ℝ H H).comp (ContinuousLinearMap.snd ℝ H (H×H))

abbrev ActualFillingJetCarrier (E : Type*) :=
  E × (ActualFillingHolderTriple E × ActualFillingHolderTriple (ActualFillingHolderTriple E))

section AbstractJet
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualFillingJetCarrierValue : ActualFillingJetCarrier E →L[ℝ] E :=
  ContinuousLinearMap.fst ℝ E (ActualFillingHolderTriple E × ActualFillingHolderTriple (ActualFillingHolderTriple E))

def actualFillingJetCarrierFirst (i : Ix3) : ActualFillingJetCarrier E →L[ℝ] E := by
  let R := ActualFillingHolderTriple (ActualFillingHolderTriple E)
  let drop : ActualFillingJetCarrier E →L[ℝ] (ActualFillingHolderTriple E × R) :=
    ContinuousLinearMap.snd ℝ E (ActualFillingHolderTriple E × R)
  let get : (ActualFillingHolderTriple E × R) →L[ℝ] ActualFillingHolderTriple E :=
    ContinuousLinearMap.fst ℝ (ActualFillingHolderTriple E) R
  exact (actualFillingHolderTripleProjection (H:=E) i).comp (get.comp drop)

def actualFillingJetCarrierSecond (i j : Ix3) : ActualFillingJetCarrier E →L[ℝ] E := by
  let R := ActualFillingHolderTriple (ActualFillingHolderTriple E)
  let drop : ActualFillingJetCarrier E →L[ℝ] (ActualFillingHolderTriple E × R) :=
    ContinuousLinearMap.snd ℝ E (ActualFillingHolderTriple E × R)
  let get : (ActualFillingHolderTriple E × R) →L[ℝ] R :=
    ContinuousLinearMap.snd ℝ (ActualFillingHolderTriple E) R
  let getI : R →L[ℝ] ActualFillingHolderTriple E :=
    actualFillingHolderTripleProjection (H:=ActualFillingHolderTriple E) i
  exact (actualFillingHolderTripleProjection (H:=E) j).comp (getI.comp (get.comp drop))
end AbstractJet

abbrev ActualFillingLocalHolderJet (S : Set SpaceModel) (α : ℝ) :=
  ActualFillingJetCarrier (↥(actualGraphHolderSubmodule S α))

def actualFillingLocalHolderSlot (S : Set SpaceModel) (α : ℝ) :
    ActualFillingLocalHolderJet S α→L[ℝ]actualGraphHolderSubmodule S α :=
  actualFillingJetCarrierValue (↥(actualGraphHolderSubmodule S α))

def actualFillingLocalHolderFirst (S : Set SpaceModel) (α : ℝ) (i : Ix3) :
    ActualFillingLocalHolderJet S α→L[ℝ]actualGraphHolderSubmodule S α :=
  actualFillingJetCarrierFirst (↥(actualGraphHolderSubmodule S α)) i

def actualFillingLocalHolderSecond (S : Set SpaceModel) (α : ℝ) (i j : Ix3) :
    ActualFillingLocalHolderJet S α→L[ℝ]actualGraphHolderSubmodule S α :=
  actualFillingJetCarrierSecond (↥(actualGraphHolderSubmodule S α)) i j


section ActualTopologicalTests
variable {E I : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

def actualFillingTopologicalDifference (P Q : E→L[ℝ]ℝ) : E→L[ℝ]ℝ :=
  ⟨{ toFun := fun x=>P x-Q x
     map_add' := fun x y=>by
       change P (x+y)-Q (x+y)=(P x-Q x)+(P y-Q y)
       rw [P.map_add,Q.map_add]; ring
     map_smul' := fun r x=>by
       change P (r • x)-Q (r • x)=r*(P x-Q x)
       rw [P.map_smul,Q.map_smul,smul_eq_mul,smul_eq_mul]; ring },
   P.continuous.sub Q.continuous⟩

def actualFillingTopologicalTestKernel (T : I→E→L[ℝ]ℝ) : Submodule ℝ E where
  carrier := {x |∀ i,T i x=0}
  zero_mem' := fun i=>(T i).map_zero
  add_mem' := fun hx hy i=>by rw [(T i).map_add,hx i,hy i,add_zero]
  smul_mem' := fun r x hx i=>by rw [(T i).map_smul,hx i,smul_zero]

theorem actualFilling_topological_test_kernel_isClosed (T : I→E→L[ℝ]ℝ) :
    IsClosed (actualFillingTopologicalTestKernel T:Set E) := by
  have L : (actualFillingTopologicalTestKernel T : Set E)=(⋂ i,{x | T i x=0}) := by
    ext x
    rw [Set.mem_iInter]
    rfl
  rw [L]
  exact isClosed_iInter (fun i=>isClosed_eq (T i).continuous continuous_const)

end ActualTopologicalTests

def actualFillingHolderSegmentTest (S : Set SpaceModel) (α : ℝ)
    (T : ActualFillingHolderAxisSegment S)
    (V W : ActualFillingLocalHolderJet S α→L[ℝ]actualGraphHolderSubmodule S α) :
    ActualFillingLocalHolderJet S α→L[ℝ]ℝ :=
  actualFillingTopologicalDifference
    (actualFillingTopologicalDifference
      ((actualFillingHolderEvalCLM α (T.path T.right)).comp V)
      ((actualFillingHolderEvalCLM α (T.path T.left)).comp V))
    ((actualFillingHolderFTCIntegral α T.path T.pathContinuous T.left T.right).comp W)

def actualFillingLocalHolderOrderTests {S : Set SpaceModel} (α : ℝ) :
    (ActualFillingHolderAxisSegment S ⊕ (Ix3×ActualFillingHolderAxisSegment S))→
      (ActualFillingLocalHolderJet S α→L[ℝ]ℝ)
  | .inl T => actualFillingHolderSegmentTest S α T
      (actualFillingLocalHolderSlot S α) (actualFillingLocalHolderFirst S α T.axis)
  | .inr (i,T) => actualFillingHolderSegmentTest S α T
      (actualFillingLocalHolderFirst S α i) (actualFillingLocalHolderSecond S α i T.axis)

abbrev ActualFillingClosedHolderJet (S : Set SpaceModel) (α : ℝ) :=
  actualFillingTopologicalTestKernel (actualFillingLocalHolderOrderTests (S:=S) α)

theorem actualFilling_closed_holder_first_reads_exact_FTC
    {S : Set SpaceModel} (α : ℝ) (j : ActualFillingClosedHolderJet S α)
    (T : ActualFillingHolderAxisSegment S) :
    j.val.1.val.1 (T.path T.right)-j.val.1.val.1 (T.path T.left)=
      ∫ t in T.left..T.right,(actualFillingLocalHolderFirst S α T.axis j.val).val.1 (T.path t) := by
  exact sub_eq_zero.mp (j.property (.inl T))

theorem actualFilling_closed_holder_second_reads_exact_FTC
    {S : Set SpaceModel} (α : ℝ) (j : ActualFillingClosedHolderJet S α)
    (i : Ix3) (T : ActualFillingHolderAxisSegment S) :
    (actualFillingLocalHolderFirst S α i j.val).val.1 (T.path T.right)-(actualFillingLocalHolderFirst S α i j.val).val.1 (T.path T.left)=
      ∫ t in T.left..T.right,(actualFillingLocalHolderSecond S α i T.axis j.val).val.1 (T.path t) := by
  exact sub_eq_zero.mp (j.property (.inr (i,T)))

theorem actualFilling_same_holder_jets_enter_without_smooth_density
    {S : Set SpaceModel} (α : ℝ) (j : ActualFillingLocalHolderJet S α)
    (first : ∀ T : ActualFillingHolderAxisSegment S,
      j.1.val.1 (T.path T.right)-j.1.val.1 (T.path T.left)=
      ∫ t in T.left..T.right,(actualFillingLocalHolderFirst S α T.axis j).val.1 (T.path t))
    (second : ∀ (i : Ix3) (T : ActualFillingHolderAxisSegment S),
      (actualFillingLocalHolderFirst S α i j).val.1 (T.path T.right)-(actualFillingLocalHolderFirst S α i j).val.1 (T.path T.left)=
      ∫ t in T.left..T.right,(actualFillingLocalHolderSecond S α i T.axis j).val.1 (T.path t)) :
    ∃ F : ActualFillingClosedHolderJet S α,F.val=j := by
  refine ⟨⟨j,?_⟩,rfl⟩
  intro s
  rcases s with T|⟨i,T⟩
  · exact sub_eq_zero.mpr (first T)
  · exact sub_eq_zero.mpr (second i T)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_closed_holder_first_reads_exact_FTC
#print axioms EMClassification.Tod4.actualFilling_closed_holder_second_reads_exact_FTC
#print axioms EMClassification.Tod4.actualFilling_same_holder_jets_enter_without_smooth_density
