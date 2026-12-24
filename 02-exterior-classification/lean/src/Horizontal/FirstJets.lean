import C30RSeatHorizontalSharpLimit

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

def c30rBaseOrigin (H : ClassificationInput (M:=M) (S:=S)) (p : C30RBase H) := c30rHeightPoint (fun _=>0) (c30rModelCenter H p)
def c30rOldKillingNormAtBase (D : RestActualOriginalPhysicalEndReceipt H τ) (p : C30RBase H) : ℝ :=
  let y := c30rSourceRoom D p (c30rBaseOrigin H p)
  Neg.neg (H.g y (H.T y) (H.T y))

def c30rBaseSlope (H : ClassificationInput (M:=M) (S:=S)) (u : C30RBase H→ℝ) (p : C30RBase H) : Ix3→ℝ :=
  fun i=>fderiv ℝ (c30rNativeHeight H u p) (c30rModelCenter H p) (endUnitAxis i)

theorem c30rBaseOrigin_inside (H : ClassificationInput (M:=M) (S:=S)) (p : C30RBase H) :
    c30rInsideSource H p (c30rBaseOrigin H p) := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  change (actualAxisRepack (c30rHeightPoint _ (c30rModelCenter H p))).2∈(extChartAt CutModel p).target
  rw [c30rHeightPoint_spatial]; exact (extChartAt CutModel p).map_source (mem_extChartAt_source p)

/-- Continuity of the physical readouts is automatic from the actual
height first jets. Neither an inverse metric limit nor a pressure
limit nor a lapse limit is postulated. One true prelimit cone pays
nondegeneracy of the unmodified original coefficient matrix. -/
theorem c30rTrueGraphFirstJetsPayBothPhysicalReadouts
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (hf : c30rOldKillingNormAtBase D p<1)
    (s : ℕ→ℝ) (u : ℕ→C30RBase H→ℝ) (w : C30RBase H→ℝ) (st : Tendsto s atTop (𝓝 0))
    (pre : ∃ n,0<(c30rPhysicalReadout D Q (s n) (u n) p).2.2)
    (heights : Tendsto (fun n=>u n p) atTop (𝓝 (w p)))
    (slopes : ∀ i,Tendsto (fun n=>c30rBaseSlope H (u n) p i) atTop (𝓝 (c30rBaseSlope H w p i))) :
    0<(c30rPhysicalReadout D Q 0 w p).2.1 ∧
    Tendsto (fun n=>c30rPhysicalReadout D Q (s n) (u n) p) atTop (𝓝 (c30rPhysicalReadout D Q 0 w p)) := by
  let z := c30rBaseOrigin H p
  let f := c30rOldKillingNormAtBase D p
  let g := c30rSourceMetric D p z
  let A := fun s=>actualPhysicalD H Q.a Q.b Q.ψ s (c30rSourceRoom D p z)
  let l := fun s=>c30rSourceL D Q p s z
  let G := fun s=>c30rGSharpFromOriginal D Q p s z
  have paid (r : ℝ) (v : C30RBase H→ℝ) :
      c30rPhysicalReadout D Q r v p=(v p,l r,c30rPRead (G r)⁻¹ (c30rBaseSlope H v p)) :=
    c30rFixedBaseClockFreeReadout D Q p r v
  obtain ⟨j,jp⟩ := pre
  rw [paid] at jp
  have origunit : IsUnit g.det := by
    apply c30rOriginalUnit_of_sharp g stationTime (c30rSourceLambda (s j)) ((l (s j))^(-(2/3):ℝ)*A (s j))
    change IsUnit (G (s j)).det
    by_contra bad
    simp only [Matrix.nonsing_inv_apply_not_isUnit _ bad,c30rPRead,Matrix.zero_apply,zero_sub,
      mul_zero,zero_mul,sub_zero,add_zero,Finset.sum_const_zero] at jp
    exact (lt_irrefl 0) jp
  have hz := c30rBaseOrigin_inside H p
  have sf : sharpNorm g stationTime=f := c30rSourceMetricClock D p z hz
  obtain ⟨lc,gc⟩ := c30rSourceParameterContinuous D Q p z hz hf
  have lp : 0<l 0 := (c30rPhysicalLUniformFloor D Q p z hf).1.trans_le ((c30rPhysicalLUniformFloor D Q p z hf).2 0 ⟨le_refl _,zero_le_one⟩).2
  have ap : 0<A 0 := by
    have e := c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q (c30rSourceRoom D p z) hf
    have v := c30rPhysicalDenominator_interval_floor Q 0 (le_refl _) zero_le_one (c30rSourceRoom D p z) e
    exact lt_of_lt_of_le (sq_pos_of_pos v.1) v.2.2.1
  have g0 : IsUnit (G 0).det := by
    apply c30rSharpUnit_of_original g stationTime (c30rSourceLambda 0) ((l 0)^(-(2/3):ℝ)*A 0) origunit (c30rSourceMetricSym D p z)
    · rw [sf]
      have fh : f<1 := hf
      simpa [sharpQ,c30rSourceLambda] using (sub_pos.mpr fh).ne'
    · exact (mul_pos (Real.rpow_pos_of_pos lp _) ap).ne'
  have base : Tendsto (fun n=>c30rPRead (G (s n))⁻¹ (c30rBaseSlope H (u n) p)) atTop
      (𝓝 (c30rPRead (G 0)⁻¹ (c30rBaseSlope H w p))) :=
    c30rActualSlopeAndMetricGivePressureLimit (G∘s) (G 0) _ _ g0 (gc.tendsto.comp st) slopes
  simp only [paid]
  exact ⟨lp,heights.prodMk_nhds ((lc.tendsto.comp st).prodMk_nhds base)⟩

theorem c30rPhysicalFirstJetExhaustion
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H) :
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
    ∀ (O : ℕ→Set (C30RBase H)) (u : ℕ→C30RBase H→ℝ) (s : ℕ→ℝ),
    (∀ k,IsOpen (O k)) → (∀ p,∃ k,p∈O k) → Tendsto s atTop (𝓝 0) → (∀ p,c30rOldKillingNormAtBase D p<1) →
    (∀ p,∀ᶠ i in atTop,
      let data := c30rPhysicalReadout D Q (s i) (u i) p
      0≤s i ∧ s i≤1 ∧ 0<data.2.1 ∧ 0<data.2.2 ∧ c30rScaledPhysicalLapse (s i) data.2.1 data.2.2≤c30rLocalMassRead (s i) data.2.1) →
    (∀ (k : ℕ) (r : ℕ→ℕ),StrictMono r→∃ (b : ℕ→ℕ) (w : C30RBase H→ℝ),StrictMono b ∧ ContMDiffOn CutModel 𝓘(ℝ,ℝ) ∞ w (O k) ∧
      ∀ p∈O k,c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p 0) (c30rNativeHeight H w p) (c30rModelCenter H p) ∧
        Tendsto (fun n=>u (r (b n)) p) atTop (𝓝 (w p)) ∧
        ∀ i,Tendsto (fun n=>c30rBaseSlope H (u (r (b n))) p i) atTop (𝓝 (c30rBaseSlope H w p i))) →
    ∃ (d : ℕ→ℕ) (w : C30RBase H→ℝ) (sectionMap : C30RBase H→H.actualOutsideOpen),StrictMono d ∧
      ContMDiff CutModel 𝓘(ℝ,ℝ) ∞ w ∧ ContMDiff CutModel STModel ∞ sectionMap ∧
      ∀ p,sectionMap p=D.product (w p,p) ∧ H.actualOrbitProjection (sectionMap p)=p ∧
        c30rZeroPhysicalGraphLaw D Q p (c30rNativeHeight H w p) ∧ Tendsto (fun n=>u (d n) p) atTop (𝓝 (w p)) := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
  intro O u s op cover st hf pre compact
  apply c30rPhysicalExhaustionGivesActualSection D Q O u s op cover st pre
  intro k r rr
  obtain ⟨b,w,bb,ws,loc⟩ := compact k r rr
  refine ⟨b,w,bb,ws,?_⟩
  intro p hp
  obtain ⟨eq,ht,sl⟩ := loc p hp
  let j := r∘b
  have jd : Tendsto j atTop atTop := rr.tendsto_atTop.comp bb.tendsto_atTop
  obtain ⟨pos,limits⟩ := c30rTrueGraphFirstJetsPayBothPhysicalReadouts D Q p (hf p) (s∘j) (u∘j) w (st.comp jd)
    ((jd.eventually (pre p)).mono (fun n hn=>hn.2.2.2.1)).exists ht sl
  exact ⟨eq,pos,limits⟩

#print axioms c30rTrueGraphFirstJetsPayBothPhysicalReadouts
#print axioms c30rPhysicalFirstJetExhaustion
end
end EMClassification.Tod4
