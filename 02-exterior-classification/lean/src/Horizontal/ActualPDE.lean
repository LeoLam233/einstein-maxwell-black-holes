import C30RSeatHorizontalDataLimit
import C30RSeatHorizontalPhysicalGap

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

def c30rPhysicalDataMap
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H) (s : ℝ) (u : C30RBase H→ℝ) (p:C30RBase H) :=
  c30rMetricSlope (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope (c30rNativeHeight H u p))

def c30rPhysicalDataPoint (H : ClassificationInput (M:=M) (S:=S)) (u:C30RBase H→ℝ) (p:C30RBase H) :=
  c30rHeightPoint (c30rNativeHeight H u p) (c30rModelCenter H p)

/-- All coefficients are from the original product metric and normalized scalars.
This takes the true prelimit equation and true jets, never a limiting PDE. -/
theorem c30rPhysicalJetGraphLimit (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (hf : c30rOldKillingNormAtBase D p<1) (s : ℕ→ℝ) (u : ℕ→C30RBase H→ℝ) (w : C30RBase H→ℝ)
    (st : Tendsto s atTop (𝓝 0))
    (pre : ∀ᶠ i in atTop,let A := c30rPhysicalReadout D Q (s i) (u i) p
      0≤s i ∧ s i≤1 ∧ 0<A.2.1 ∧ 0<A.2.2 ∧ c30rScaledPhysicalLapse (s i) A.2.1 A.2.2≤c30rLocalMassRead (s i) A.2.1)
    (old : ∀ᶠ i in atTop,
      DifferentiableAt ℝ (c30rPhysicalDataMap D Q (s i) (u i) p) (c30rPhysicalDataPoint H (u i) p) ∧
      c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p (s i)) (c30rNativeHeight H (u i) p) (c30rModelCenter H p))
    (wd : DifferentiableAt ℝ (c30rPhysicalDataMap D Q 0 w p) (c30rPhysicalDataPoint H w p))
    (ht : Tendsto (fun i=>u i p) atTop (𝓝 (w p)))
    (val : Tendsto (fun i=>c30rPhysicalDataMap D Q (s i) (u i) p (c30rPhysicalDataPoint H (u i) p)) atTop
      (𝓝 (c30rPhysicalDataMap D Q 0 w p (c30rPhysicalDataPoint H w p))))
    (jet : ∀ a,Tendsto (fun i=>fderiv ℝ (c30rPhysicalDataMap D Q (s i) (u i) p) (c30rPhysicalDataPoint H (u i) p) (eAxis a)) atTop
      (𝓝 (fderiv ℝ (c30rPhysicalDataMap D Q 0 w p) (c30rPhysicalDataPoint H w p) (eAxis a)))) :
    c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p 0) (c30rNativeHeight H w p) (c30rModelCenter H p) ∧
    ∀ a,Tendsto (fun i=>c30rBaseSlope H (u i) p a) atTop (𝓝 (c30rBaseSlope H w p a)) := by
  have slope (a : Ix3) : Tendsto (fun i=>c30rBaseSlope H (u i) p a) atTop (𝓝 (c30rBaseSlope H w p a)) := by
    have sl : Tendsto (fun n=>(c30rPhysicalDataMap D Q (s n) (u n) p (c30rPhysicalDataPoint H (u n) p)).2) atTop
        (𝓝 ((c30rPhysicalDataMap D Q 0 w p (c30rPhysicalDataPoint H w p)).2)) := continuous_snd.continuousAt.tendsto.comp val
    have take := tendsto_pi_nhds.mp sl a
    simpa only [c30rPhysicalDataMap,c30rMetricSlope,c30rHeightSlope,c30rPhysicalDataPoint,c30rHeightPoint_spatial,c30rBaseSlope] using take
  obtain ⟨lp,prices⟩ := c30rTrueGraphFirstJetsPayBothPhysicalReadouts D Q p hf s u w st (pre.mono (fun _ h=>h.2.2.2.1)).exists ht slope
  have LP := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp prices
  have PP := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp prices
  have pp := (c30rClosedContactPaysLimitingCone s _ _ _ _ st LP PP lp pre).2.1
  refine ⟨c30rOriginalSharpEquationSurvivesTrueJetsViaData (fun i=>c30rGSharpFromOriginal D Q p (s i)) (c30rGSharpFromOriginal D Q p 0)
    (fun i=>c30rNativeHeight H (u i) p) (c30rNativeHeight H w p) (c30rModelCenter H p) ?_ pp wd val jet (old.mono (fun _ h=>h.2)),slope⟩
  filter_upwards [pre,old] with i a b
  exact ⟨a.2.2.2.1,b.1⟩

theorem c30rPhysicalSecondJetExhaustion
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H) :
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
    ∀ (O : ℕ→Set (C30RBase H)) (u : ℕ→C30RBase H→ℝ) (s : ℕ→ℝ),
    (∀ k,IsOpen (O k)) → (∀ p,∃ k,p∈O k) → Tendsto s atTop (𝓝 0) → (∀ p,c30rOldKillingNormAtBase D p<1) →
    (∀ p,∀ᶠ i in atTop,
      let data := c30rPhysicalReadout D Q (s i) (u i) p
      0≤s i ∧ s i≤1 ∧ 0<data.2.1 ∧ 0<data.2.2 ∧ c30rScaledPhysicalLapse (s i) data.2.1 data.2.2≤c30rLocalMassRead (s i) data.2.1) →
    (∀ p,∀ᶠ i in atTop,DifferentiableAt ℝ (c30rPhysicalDataMap D Q (s i) (u i) p) (c30rPhysicalDataPoint H (u i) p) ∧
      c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p (s i)) (c30rNativeHeight H (u i) p) (c30rModelCenter H p)) →
    (∀ (k : ℕ) (r : ℕ→ℕ),StrictMono r→∃ (b : ℕ→ℕ) (w : C30RBase H→ℝ),StrictMono b ∧ ContMDiffOn CutModel 𝓘(ℝ,ℝ) ∞ w (O k) ∧
      ∀ p∈O k,DifferentiableAt ℝ (c30rPhysicalDataMap D Q 0 w p) (c30rPhysicalDataPoint H w p) ∧
        Tendsto (fun n=>u (r (b n)) p) atTop (𝓝 (w p)) ∧
        Tendsto (fun n=>c30rPhysicalDataMap D Q (s (r (b n))) (u (r (b n))) p (c30rPhysicalDataPoint H (u (r (b n))) p)) atTop
          (𝓝 (c30rPhysicalDataMap D Q 0 w p (c30rPhysicalDataPoint H w p))) ∧
        ∀ a,Tendsto (fun n=>fderiv ℝ (c30rPhysicalDataMap D Q (s (r (b n))) (u (r (b n))) p)
            (c30rPhysicalDataPoint H (u (r (b n))) p) (eAxis a)) atTop
          (𝓝 (fderiv ℝ (c30rPhysicalDataMap D Q 0 w p) (c30rPhysicalDataPoint H w p) (eAxis a)))) →
    ∃ (d : ℕ→ℕ) (w : C30RBase H→ℝ) (sectionMap : C30RBase H→H.actualOutsideOpen),StrictMono d ∧
      ContMDiff CutModel 𝓘(ℝ,ℝ) ∞ w ∧ ContMDiff CutModel STModel ∞ sectionMap ∧
      ∀ p,sectionMap p=D.product (w p,p) ∧ H.actualOrbitProjection (sectionMap p)=p ∧
        c30rZeroPhysicalGraphLaw D Q p (c30rNativeHeight H w p) ∧ Tendsto (fun n=>u (d n) p) atTop (𝓝 (w p)) := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
  intro O u s op cover st hf pre old compact
  apply c30rPhysicalFirstJetExhaustion D Q O u s op cover st hf pre
  intro k r rr
  obtain ⟨b,w,bb,ws,loc⟩ := compact k r rr
  refine ⟨b,w,bb,ws,?_⟩
  intro p hp
  let j := r∘b
  have jd : Tendsto j atTop atTop := rr.tendsto_atTop.comp bb.tendsto_atTop
  obtain ⟨wd,ht,v,d⟩ := loc p hp
  obtain ⟨eq,sl⟩ := c30rPhysicalJetGraphLimit D Q p (hf p) (s∘j) (u∘j) w (st.comp jd) (jd.eventually (pre p))
    (jd.eventually (old p)) wd ht v d
  exact ⟨eq,ht,sl⟩
#print axioms c30rPhysicalJetGraphLimit
#print axioms c30rPhysicalSecondJetExhaustion
end
end EMClassification.Tod4
