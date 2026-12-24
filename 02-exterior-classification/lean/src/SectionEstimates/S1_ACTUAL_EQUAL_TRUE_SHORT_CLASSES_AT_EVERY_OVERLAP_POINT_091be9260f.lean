import TOD4_TOD5_S1_ACTUAL_THE_SMOOTH_FIXED_CLOCK_READ_IS_THE_ACTUAL_SHORT_TRANSVERSE_CHART_CHANGE
import TOD4_TOD5_S1_ACTUAL_THE_OPEN_SPAN_OF_TRUE_TRANSVERSE_COORDINATES_INHERITS_ITS_OWN_SMOOTH_BASE_WITH_EXACT_TRANSITIONS_R3

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology ContDiff
noncomputable section
variable {X : Type*} [TopologicalSpace X]

/-- One actual transverse coordinate and the larger native clock
product from which it was obtained. The larger product can leave
the cropped source, but reads exactly the same actual elapsed
short flow wherever both descriptions apply. -/
structure ActualS1LargerProductForShortTransverseChart
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r) (τ : X→ℝ) where
  e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel
  F : OpenPartialHomeomorph (ℝ×SpaceModel) X
  a : ℝ
  base : ∀ y∈e.target,F (a,y)∈U
  read : ∀ y (Y : y∈e.target),
    e.symm y=Quotient.mk (actualS1ShortLocalFlowSetoid U φ r A) ⟨F (a,y),base y Y⟩
  clk : ∀ z∈F.source,τ (F z)=z.1
  full : ∀ y∈e.target,∀ t∈Icc (a-r) (a+r),(t,y)∈F.source
  move : ∀ y∈e.target,∀ t∈Ioo (a-r) (a+r),φ (t-a,F (a,y))=F (t,y)

set_option maxHeartbeats 3100000 in
/-- A transition between two genuine overlapping transverse
charts is checked at the actual common copied point and fixed
receiving clock. The common point and the whole surrounding
temporary motion follow from the original short class, not an
independently assumed overlap equation. No global smooth flow on
the separated quotient is used. -/
theorem actualS1_actual_short_classes_produce_the_true_fixed_clock_overlap_and_every_smooth_chart_change
    (U : Set X) (Uo : IsOpen U) (φ : ℝ×X→X) (r : ℝ)
    (A : ActualS1ShortLocalFlowData U φ r) (τ : X→ℝ)
    (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (P G : ActualS1LargerProductForShortTransverseChart U φ r A τ)
    (trueSmooth : ∀ u v,(G.a,u)∈P.F.source→(G.a,v)∈G.F.source→P.F (G.a,u)=G.F (G.a,v)→
      ∃ N : OpenPartialHomeomorph X SpaceTimeModel,
        P.F (G.a,u)∈N.source∧ContDiffAt ℝ ∞ (N∘P.F) (G.a,u)∧
          ContDiffAt ℝ ∞ (G.F.symm∘N.symm) (N (P.F (G.a,u)))) :
    ContDiffOn ℝ ∞ (P.e.symm.trans G.e) (P.e.symm.trans G.e).source := by
  intro y Y
  have yP : y∈P.e.target := Y.1
  have yG : P.e.symm y∈G.e.source := Y.2
  let z := G.e (P.e.symm y)
  have zG : z∈G.e.target := G.e.map_source yG
  let q := Quotient.mk (actualS1ShortLocalFlowSetoid U φ r A)
  let i : U := ⟨P.F (P.a,y),P.base y yP⟩
  let j : U := ⟨G.F (G.a,z),G.base z zG⟩
  have qEq : q i=q j :=
    (P.read y yP).symm.trans ((G.e.left_inv yG).symm.trans (G.read z zG))
  obtain ⟨δ,dδ,hit⟩ : ∃ δ∈Icc (-r) r,φ (δ,i.val)=j.val := Quotient.exact qEq
  have dδ' : δ∈Icc (-(2*r)) (2*r) :=
    ⟨by linarith only [A.positive,dδ.1],by linarith only [A.positive,dδ.2]⟩
  have δ' : δ∈Ioo (-r) r := abs_lt.mp (A.nonreturn _ i.property _ j.property _ dδ' hit)
  have ia : (P.a,y)∈P.F.source := P.full y yP _ ⟨by linarith only [A.positive],by linarith only [A.positive]⟩
  have ja : (G.a,z)∈G.F.source := G.full z zG _ ⟨by linarith only [A.positive],by linarith only [A.positive]⟩
  have hh := clk i.val i.property δ dδ
  change τ (φ (δ,i.val))=τ (P.F (P.a,y))+δ at hh
  rw [hit,P.clk _ ia] at hh
  have jd : G.a=P.a+δ := (G.clk _ ja).symm.trans hh
  have BA : G.a∈Ioo (P.a-r) (P.a+r) :=
    ⟨by linarith only [δ'.1,jd],by linarith only [δ'.2,jd]⟩
  have Δ : G.a-P.a=δ := by linarith only [jd]
  have ba : (G.a,y)∈P.F.source := P.full y yP _ (Ioo_subset_Icc_self BA)
  have meet : P.F (G.a,y)=G.F (G.a,z) := by
    rw [←P.move y yP _ BA,Δ]
    exact hit
  obtain ⟨N,NN,NS,IS⟩ := trueSmooth y z ba ja meet
  have nearby : ∀ᶠ w in 𝓝 y,φ (G.a-P.a,P.F (P.a,w))=P.F (G.a,w) :=
    (P.e.open_target.eventually_mem yP).mono fun w W=>P.move w W _ BA
  have TS := actualS1_its_true_transverse_chart_change_is_the_smooth_fixed_clock_read_in_the_larger_products
    τ U Uo φ r A P.F G.F N P.a G.a y z ⟨ia,ba,ja⟩ meet NN NS IS P.clk G.clk
    (by rwa [Δ]) nearby P.e G.e P.base G.base P.read G.read yP zG
  exact TS.contDiffWithinAt

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_actual_short_classes_produce_the_true_fixed_clock_overlap_and_every_smooth_chart_change
