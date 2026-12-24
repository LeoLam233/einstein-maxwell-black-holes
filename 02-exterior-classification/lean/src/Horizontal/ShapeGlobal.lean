import C30RSeatHorizontalMeasuredGlobal
import C30RSeatHorizontalPhysicalShapeTrace

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

def c30rZeroIntrinsicGeometryAt (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (w:SpaceModel→ℝ):Prop :=
  let b:=c30rModelCenter H p
  let h:=c30rTrueInducedHorizontalGram D Q p 0 w
  let X:=c30rGenuineHorizontalShift D Q p 0 w
  let K:=c30rOriginalStationaryShape D Q p 0 w b
  actualHorizontalIntrinsicDivergence h X b=0 ∧ Matrix.trace ((h b)⁻¹*K)=0

theorem c30rSmoothOrbitHeightInItsOwnChart (H:ClassificationInput (M:=M) (S:=S)) :
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
    ∀ (w:C30RBase H→ℝ),ContMDiff CutModel RModel ∞ w→∀ p,ContDiffAt ℝ ∞ (c30rNativeHeight H w p) (c30rModelCenter H p) := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
  intro w sm p
  let e:=extChartAt CutModel p
  have ins:e p∈e.target:=e.map_source (mem_extChartAt_source p)
  have inv:ContMDiffAt CutModel CutModel ∞ e.symm (e p):=(contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds ins)
  exact contMDiffAt_iff_contDiffAt.mp (sm.contMDiffAt.comp (e p) inv)

theorem c30rTrueZeroGraphPaysHorizontalGeometry (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (w:SpaceModel→ℝ) (wd:ContDiffAt ℝ 2 w (c30rModelCenter H p)) (hf:c30rOldKillingNormAtBase D p<1)
    (law:c30rZeroPhysicalGraphLaw D Q p w) : c30rZeroIntrinsicGeometryAt D Q p w := by
  let b:=c30rModelCenter H p
  obtain ⟨inside,norm⟩:=c30rGenuineHeightReadsOldNorm D p w
  have gap:c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1:=norm.trans_lt hf
  obtain ⟨eq,_,_,hp,_,_⟩:=law
  have z:(0:ℝ)∈Ico (0:ℝ) 1:=⟨le_refl _,zero_lt_one⟩
  exact ⟨(c30rTrueSharpEquationIffIntrinsicGeometry D Q p 0 z w b wd inside gap hp).mp eq,
     (c30rTrueSharpEquationIffKillingShapeTrace D Q p 0 z w b wd inside gap hp).2.mp eq⟩

theorem c30rActualFillingC2GivesGlobalKillingShapeTrace
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H) :
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
    ∀ (O : ℕ→Set (C30RBase H)) (u : ℕ→C30RBase H→ℝ) (s : ℕ→ℝ),
    (∀ k,IsOpen (O k)) → (∀ p,∃ k,p∈O k) → Tendsto s atTop (𝓝 0) → (∀ p,c30rOldKillingNormAtBase D p<1) →
    (∀ p,∀ᶠ i in atTop,
      let data := c30rPhysicalReadout D Q (s i) (u i) p
      0≤s i ∧ s i≤1 ∧ 0<data.2.1 ∧ 0<data.2.2 ∧ c30rScaledPhysicalLapse (s i) data.2.1 data.2.2≤c30rLocalMassRead (s i) data.2.1) →
    (∀ p,∀ᶠ i in atTop,
      c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p (s i)) (c30rNativeHeight H (u i) p) (c30rModelCenter H p) ∧
      DifferentiableAt ℝ (fderiv ℝ (c30rNativeHeight H (u i) p)) (c30rModelCenter H p)) →
    (∀ (k : ℕ) (r : ℕ→ℕ),StrictMono r→∃ (b : ℕ→ℕ) (w : C30RBase H→ℝ),StrictMono b ∧ ContMDiffOn CutModel 𝓘(ℝ,ℝ) ∞ w (O k) ∧
      ∀ p∈O k,DifferentiableAt ℝ (fderiv ℝ (c30rNativeHeight H w p)) (c30rModelCenter H p) ∧
        Tendsto (fun n=>u (r (b n)) p) atTop (𝓝 (w p)) ∧
        Tendsto (fun n=>fderiv ℝ (c30rNativeHeight H (u (r (b n))) p) (c30rModelCenter H p)) atTop
          (𝓝 (fderiv ℝ (c30rNativeHeight H w p) (c30rModelCenter H p))) ∧
        Tendsto (fun n=>fderiv ℝ (fderiv ℝ (c30rNativeHeight H (u (r (b n))) p)) (c30rModelCenter H p)) atTop
          (𝓝 (fderiv ℝ (fderiv ℝ (c30rNativeHeight H w p)) (c30rModelCenter H p)))) →
    ∃ (d : ℕ→ℕ) (w : C30RBase H→ℝ) (sectionMap : C30RBase H→H.actualOutsideOpen),StrictMono d ∧
      ContMDiff CutModel 𝓘(ℝ,ℝ) ∞ w ∧ ContMDiff CutModel STModel ∞ sectionMap ∧
      ∀ p,sectionMap p=D.product (w p,p) ∧ H.actualOrbitProjection (sectionMap p)=p ∧
        c30rZeroPhysicalGraphLaw D Q p (c30rNativeHeight H w p) ∧ c30rZeroMeasuredSectionAt D Q p (c30rNativeHeight H w p) ∧ c30rZeroIntrinsicGeometryAt D Q p (c30rNativeHeight H w p) ∧ Tendsto (fun n=>u (d n) p) atTop (𝓝 (w p)) := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
  intro O u s op cover st hf pre eq compact
  obtain ⟨d,w,σ,dm,ws,ss,points⟩:=c30rActualFillingC2GivesMeasuredGlobalSection D Q O u s op cover st hf pre eq compact
  refine ⟨d,w,σ,dm,ws,ss,?_⟩
  intro p
  obtain ⟨event,proj,law,meas,lim⟩:=points p
  exact ⟨event,proj,law,meas,c30rTrueZeroGraphPaysHorizontalGeometry D Q p (c30rNativeHeight H w p)
    ((c30rSmoothOrbitHeightInItsOwnChart H w ws p).of_le (by norm_num)) (hf p) law,lim⟩

#print axioms c30rActualFillingC2GivesGlobalKillingShapeTrace
end
end EMClassification.Tod4
