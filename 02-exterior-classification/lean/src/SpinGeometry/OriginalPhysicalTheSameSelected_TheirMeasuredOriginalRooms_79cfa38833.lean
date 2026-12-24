import C30RTod5TheSameSharpComparisonRoomsActuallyGiveEveryOriginalMovingMaximalGermR3
import C30RTod5OneActualCofinalHeightHasItsOriginalHorizontalShapeAndContactBoundR9

/-! Global selection of the original horizontal slice uses the
actual cofinal family at the same chosen canonical normalization.
Pointwise bounds, tail compatibility, and eventual differentiable
graph germs all follow from each same registered native room.
They are not separately assumed as limit facts. -/

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology BoundedContinuousFunction ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- The same positive graphs on their varying compact fills give
the actual uncut horizontal maximal graph once each original point
has the measured retained comparison room. Retain the original
normalized height and the pointwise physical contact inequality. -/
theorem c30rTod2_one_actual_cofinal_positive_filling_family_and_its_registered_comparison_rooms_pay_the_original_horizontal_section_with_its_sharp_contact_cap
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (Y : ℕ→Type*) [∀ n,TopologicalSpace (Y n)] [∀ n,T2Space (Y n)]
    [∀ n,ChartedSpace SpaceModel (Y n)] [∀ n,IsManifold CutModel ∞ (Y n)]
    (A : ∀ n,ActualSpatialMetricAtlas (Y n)) (F : ∀ n,ActualFillingNativeADMAtlas (A n))
    (h : ∀ n,Y n→ᵇℝ) (t : ℕ→ℝ) (tL : Tendsto t atTop (𝓝 0))
    (u : ℕ→C30RBase H→ℝ) (q₀ : C30RBase H)
    (h0 : ∀ᶠ n in atTop,u n q₀=0)
    (C : ∀ n q,ContDiffOn ℝ ∞ (h n∘((A n).chart q).symm) ((A n).chart q).target)
    (P : ∀ n,(F n).pressureAdmissible (t n) (h n))
    (Z : ∀ n,actualFillingCompactADMPhysicalResidual (A n) (F n) (t n) (h n)=0)
    (raw : ∀ p,c30rOldKillingNormAtBase D p<1)
    (pre : ∀ p,∀ᶠ n in atTop,
      let A₀ := c30rPhysicalReadout D Q (t n) (u n) p
      t n∈Icc (0:ℝ) 1 ∧ 0<A₀.2.1 ∧ 0<A₀.2.2 ∧
      c30rScaledPhysicalLapse (t n) A₀.2.1 A₀.2.2≤c30rLocalMassRead (t n) A₀.2.1) :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    (∀ p : C30RBase H,
      let x := c30rModelCenter H p
      let w := fun n=>c30rNativeHeight H (u n) p
      let G := fun r=>c30rGSharpFromOriginal D Q p r
      ∃ (b : ∀ n,Y n) (V : Set SpaceModel) (N : ℕ) (lo hi : ℝ),
      IsOpen V ∧ V⊆(extChartAt CutModel p).target ∧
      (∀ y∈V,∀ v : SpaceModel→ℝ,c30rOriginalF H (c30rLocalGraphInSpacetime D p v y)<1) ∧
      (∀ n≥N,∀ y∈V,w n y∈Icc lo hi) ∧
      (∀ n≥N,V⊆((A n).chart (b n)).target) ∧
      (∀ n≥N,EqOn (w n) (h n∘((A n).chart (b n)).symm) V) ∧
      (∀ n≥N,∀ a y,y∈V→G (t n) (actualAxisRepack.symm (a,y))=
        (F n).metricAt (t n) (b n) (actualAxisRepack.symm (a,y))) ∧
      Nonempty (C30RTod5SharpCoreComparisonOrbitRoom G t w 0 x V N)) →
    ∃ (d : ℕ→ℕ) (w : C30RBase H→ℝ) (σ : C30RBase H→H.actualOutsideOpen),
      StrictMono d ∧ ContMDiff CutModel RModel ∞ w ∧ w q₀=0 ∧
      ContMDiff CutModel STModel ∞ σ ∧
      ∀ p,σ p=D.product (w p,p) ∧ H.actualOrbitProjection (σ p)=p ∧
        c30rZeroPhysicalGraphLaw D Q p (c30rNativeHeight H w p) ∧
        c30rZeroMeasuredSectionAt D Q p (c30rNativeHeight H w p) ∧
        c30rZeroIntrinsicGeometryAt D Q p (c30rNativeHeight H w p) ∧
        Tendsto (fun n=>u (d n) p) atTop (𝓝 (w p)) := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro room
  have real (p : C30RBase H) :
      (∃ lo hi : ℝ,∀ᶠ n in atTop,u n p∈Icc lo hi) ∧
      (∀ ε>0,∃ N : ℕ,∀ᶠ q in 𝓝 p,∀ n≥N,dist (u n q) (u n p)<ε) ∧
      ∀ d : ℕ→ℕ,StrictMono d→Nonempty (C30RTod5CofinalOriginalFirstJetRoom D Q 0 u d p) := by
    obtain ⟨b,V,N,lo,hi,Vo,VT,gap,height,chart,readH,readG,W⟩ := room p
    exact c30rTod5_one_original_sharp_comparison_room_produces_all_its_cofinal_native_first_jet_limits
      D Q p Y A F b h t 0 ⟨le_rfl,zero_le_one⟩ tL u C P Z V Vo N lo hi
      VT (Or.inr gap) height chart readH readG W
  exact c30rTod5_the_same_cofinal_original_heights_give_one_horizontal_maximal_section_with_its_own_contact_cap
    D Q q₀ u t tL h0 (fun p=>(real p).1) (fun p=>(real p).2.1) raw pre
    (fun d dm p _ _=>(real p).2.2 d dm)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_one_actual_cofinal_positive_filling_family_and_its_registered_comparison_rooms_pay_the_original_horizontal_section_with_its_sharp_contact_cap
