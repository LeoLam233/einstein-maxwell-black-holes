import TOD4_TOD5_S1_ACTUAL_THE_SAME_SHORT_CLASS_FORCES_THE_FULL_LABELLED_OVERLAP_OF_TWO_LARGER_ORIGINAL_TEMPORAL_PRODUCTS_R3
import TOD4_TOD5_S1_ACTUAL_EXACT_FIRST_TEMPORAL_CLOCK_MAKES_THE_TRUE_TRANSVERSE_SLICE_AN_OPEN_CHART_OF_ITS_OWN_QUOTIENT

open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The transverse transition is read by staying in the first
larger smooth product up to the fixed clock of the second
screen and then using the second inverse. It does not need
smoothness of a global quotient-flow map, or even assert that
the whole long product stays in the smaller quotient source. -/
theorem actualS1_same_short_quotient_transition_is_the_smooth_fixed_clock_read_between_two_true_larger_products
    {X : Type*} [TopologicalSpace X] (τ : X→ℝ)
    (U : Set X) (Uo : IsOpen U) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (F G : OpenPartialHomeomorph (ℝ×SpaceModel) X)
    (N : OpenPartialHomeomorph X SpaceTimeModel)
    (a b : ℝ) (y z : SpaceModel)
    (source : (a,y)∈F.source∧(b,y)∈F.source∧(b,z)∈G.source)
    (join : F (b,y)=G (b,z)) (yU : F (a,y)∈U) (zU : G (b,z)∈U)
    (nG : F (b,y)∈N.source)
    (FS : ContDiffAt ℝ ∞ (N∘F) (b,y))
    (GS : ContDiffAt ℝ ∞ (G.symm∘N.symm) (N (F (b,y))))
    (Fclk : ∀ q∈F.source,τ (F q)=q.1) (Gclk : ∀ q∈G.source,τ (G q)=q.1)
    (short : b-a∈Icc (-r) r)
    (flow : ∀ᶠ w in 𝓝 y,φ (b-a,F (a,w))=F (b,w)) :
    let R := actualS1ShortLocalFlowSetoid U φ r A
    let t (w : SpaceModel) := (G.symm (F (b,w))).2
    ContDiffAt ℝ ∞ t y ∧
      ∀ᶠ w in 𝓝 y,∃ (p q : U),p.val=F (a,w)∧q.val=G (b,t w)∧
        Quotient.mk R p=Quotient.mk R q := by
  intro R t
  let f (w : SpaceModel) := F (a,w)
  let g (w : SpaceModel) := F (b,w)
  have pC (c : ℝ) : Continuous (fun w : SpaceModel=>(c,w)) := continuous_const.prodMk continuous_id
  have c₁ : ContinuousAt f y :=
    (F.continuousOn.continuousAt (F.open_source.mem_nhds source.1)).comp (pC a).continuousAt
  have c₂ : ContinuousAt g y :=
    (F.continuousOn.continuousAt (F.open_source.mem_nhds source.2.1)).comp (pC b).continuousAt
  have T : g y∈G.target := by
    change F (b,y)∈G.target
    rw [join]
    exact G.map_source source.2.2
  have YG : g y∈U := by
    change F (b,y)∈U
    rwa [join]
  let t₀ := Prod.snd∘((G.symm∘N.symm)∘(N∘g))
  have tS : ContDiffAt ℝ ∞ t₀ y :=
    (GS.comp y (FS.comp y (contDiffAt_const.prodMk contDiffAt_id))).snd
  have tE : t=ᶠ[𝓝 y] t₀ := by
    filter_upwards [c₂.tendsto.eventually (N.open_source.eventually_mem nG)] with w W
    change (G.symm (g w)).2=(G.symm (N.symm (N (g w)))).2
    rw [N.left_inv W]
  refine ⟨tS.congr_of_eventuallyEq tE,?_⟩
  have B0 : ∀ᶠ w in 𝓝 y,(b,w)∈F.source := (pC b).continuousAt.tendsto.eventually (F.open_source.eventually_mem source.2.1)
  have B1 : ∀ᶠ w in 𝓝 y,g w∈U∩G.target :=
    c₂.tendsto.eventually ((Uo.inter G.open_target).eventually_mem ⟨YG,T⟩)
  filter_upwards [flow,B0,B1,c₁.tendsto.eventually (Uo.eventually_mem yU)] with w M F' B W
  have G' : G.symm (g w)∈G.source := G.map_target B.2
  have e : G (G.symm (g w))=g w := G.right_inv B.2
  have k := Gclk _ G'
  rw [e,Fclk (b,w) F'] at k
  have eq : G (b,t w)=g w := by
    change b=(G.symm (g w)).1 at k
    have pair : (b,(G.symm (g w)).2)=G.symm (g w) := Prod.ext k rfl
    exact (congrArg (fun q=>G q) pair).trans e
  refine ⟨⟨f w,W⟩,⟨g w,B.1⟩,rfl,eq.symm,?_⟩
  exact Quotient.sound (show R.r ⟨f w,W⟩ ⟨g w,B.1⟩ from ⟨b-a,short,M⟩)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_short_quotient_transition_is_the_smooth_fixed_clock_read_between_two_true_larger_products

