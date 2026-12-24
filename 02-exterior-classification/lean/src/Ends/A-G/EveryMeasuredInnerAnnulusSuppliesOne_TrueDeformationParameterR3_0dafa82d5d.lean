import C30RSeatEndsTheSameGenuineExtremeSpacetimeEndPaysJointAllWordBoundsAndUniformLinearErrorsForItsOriginalMetricVelocityAndThreeArbitrarilyIndexedPhysicalADMReadingsOnEveryTrueAngularAnnulusR2
import C30RSeatEndsTheOriginalFiniteMetricVelocityAndThreeErnstColumnsOfOneTrueHorizontalSpacetimeChartReproduceItsActualNonlinearSharpTensorAndNonsingularValueRangeR3
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]


open MeasureTheory
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin


local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))

local notation "Book" => (OriginalSharpSpacetimeReadingIndex→ℝ)
def actualSharpEndBookOfSlots (ε s:ℝ)(G:ℝ→E→FourMatrix)(V:ℝ→E→E)(pot:Fin 3→ℝ→E→ℝ)(z:E):Book:=
 originalSharpSpacetimeReadingBook s (G ε z) (V ε z) (pot 0 ε z) (pot 1 ε z) (pot 2 ε z)
def actualSharpEndBookOfTrace (s:ℝ)(G:E→FourMatrix)(V:E→E)(pot:Fin 3→E→ℝ)(z:E):Book:=
 originalSharpSpacetimeReadingBook s (G z) (V z) (pot 0 z) (pot 1 z) (pot 2 z)

theorem each_exact_original_positive_dilation_and_closed_deformation_parameter_share_one_spatial_end_field_book_with_all_true_word_prices
 (K O:Set E)(oo:IsOpen O)(ko:K⊆O)(d:ℝ)
 (G:ℝ→E→FourMatrix)(G₀:E→FourMatrix)(V:ℝ→E→E)(V₀:E→E)(pot:Fin 3→ℝ→E→ℝ)(ref:Fin 3→E→ℝ)
 (g:∀a b,OriginalPhysicalSharpJetOnRoom K O d (fun ε z=>G ε z a b) (fun z=>G₀ z a b))
 (v:∀a,OriginalPhysicalSharpJetOnRoom K O d (fun ε z=>V ε z a) (fun z=>V₀ z a))
 (q:∀k,OriginalPhysicalSharpJetOnRoom K O d (pot k) (ref k)):
 let P:=↥(Ioo (0:ℝ) d)×↥(Icc (0:ℝ) 1)
 let f:=fun (p:P)=>actualSharpEndBookOfSlots p.1.val p.2.val G V pot
 let h:=fun (p:P)=>actualSharpEndBookOfTrace p.2.val G₀ V₀ ref
 (∀p,ContDiffOn ℝ ∞ (f p) O) ∧ (∀p,ContDiffOn ℝ ∞ (h p) O) ∧
 OriginalSharpAnnularJetControl K (fun p:P=>p.1.val) f h:=by
 intro P f h
 let step:=fun p:P=>p.1.val
 have en(p:P):0≤step p:=p.1.property.1.le
 let Good: (P→E→ℝ)→(P→E→ℝ)→Prop:=fun a a₀=>(∀p,ContDiffOn ℝ ∞ (a p) O)∧(∀p,ContDiffOn ℝ ∞ (a₀ p) O)∧OriginalSharpAnnularJetControl K step a a₀
 have liftSlot(a:ℝ→E→ℝ)(a₀:E→ℝ)(cost:OriginalPhysicalSharpJetOnRoom K O d a a₀):Good (fun p=>a p.1.val) (fun _=>a₀):=by
  refine ⟨fun p=>cost.1 _ p.1.property,fun _=>cost.2.1,?_⟩
  intro I;obtain ⟨B,bp,C,cp,estimate⟩:=cost.2.2 I
  exact ⟨B,bp,C,cp,fun p=>estimate p.1⟩
 have one(k:OriginalSharpSpacetimeReadingIndex):Good (fun p z=>f p z k) (fun p z=>h p z k):=by
  rcases k with _|ij
  · refine ⟨fun _=>contDiffOn_const,fun _=>contDiffOn_const,?_⟩
    exact the_same_physical_deformation_parameter_contributes_only_its_original_zeroth_jet K step (fun p:P=>p.2.val) 1 zero_le_one (fun p=>by rw [abs_of_nonneg p.2.property.1];exact p.2.property.2)
  rcases ij with ij|k
  · exact liftSlot _ _ (g ij.1 ij.2)
  rcases k with k|k
  · exact liftSlot _ _ (v k)
  · fin_cases k <;>first | exact liftSlot _ _ (q 0) | exact liftSlot _ _ (q 1) | exact liftSlot _ _ (q 2)
 refine ⟨fun p=>contDiffOn_pi.mpr (fun k=>(one k).1 p),fun p=>contDiffOn_pi.mpr (fun k=>(one k).2.1 p),?_⟩
 exact the_original_pointwise_compact_jet_estimates_for_all_slots_of_a_finite_physical_field_book_assemble_on_the_same_annulus K step en (fun _=>O) (fun _=>oo) (fun _=>ko) _ _ (fun k=>(one k).1) (fun k=>(one k).2.1) (fun k=>(one k).2.2)


end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_exact_original_positive_dilation_and_closed_deformation_parameter_share_one_spatial_end_field_book_with_all_true_word_prices
