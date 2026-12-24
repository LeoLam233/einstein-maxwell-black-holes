import C30RSeatHorizontalTrueC2

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem c30rOriginalFillingC2GivesPhysicalSection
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
        c30rZeroPhysicalGraphLaw D Q p (c30rNativeHeight H w p) ∧ Tendsto (fun n=>u (d n) p) atTop (𝓝 (w p)) := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
  intro O u s op cover st hf pre eq compact
  apply c30rPhysicalFirstJetExhaustion D Q O u s op cover st hf pre
  intro k r rr
  obtain ⟨b,w,bb,ws,loc⟩ := compact k r rr
  refine ⟨b,w,bb,ws,?_⟩
  intro p hp
  let j:=r∘b
  have jd : Tendsto j atTop atTop := rr.tendsto_atTop.comp bb.tendsto_atTop
  obtain ⟨wd,ht,sl,dd⟩ := loc p hp
  have ep:=jd.eventually (eq p)
  obtain ⟨law,slopes⟩:=c30rTrueHeightC2PaysPhysicalPDE D Q p (hf p) (s∘j) (u∘j) w (st.comp jd) (jd.eventually (pre p))
    (ep.mono (fun _ e=>e.1)) ht (ep.mono (fun _ e=>e.2)) wd sl dd
  exact ⟨law,ht,slopes⟩

#print axioms c30rOriginalFillingC2GivesPhysicalSection
end
end EMClassification.Tod4
