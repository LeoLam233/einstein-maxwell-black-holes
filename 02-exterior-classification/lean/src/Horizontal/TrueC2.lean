import C30RSeatHorizontalActualPDE
import C30RSeatHorizontalCoefficientJets
import C30RSeatHorizontalJetTransport
import C30RSeatHorizontalHessianRead

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem c30rReadCombinedJet (G : Cov2) (f : GraphSlopeField) (z : SpaceTimeModel)
    (gs : DifferentiableAt ℝ G z) (ds : DifferentiableAt ℝ f z) (h : SpaceTimeModel) :
    fderiv ℝ (c30rMetricSlope G f) z h=(fderiv ℝ G z h,fderiv ℝ f z h) := by
  have d : HasFDerivAt (c30rMetricSlope G f) ((fderiv ℝ G z).prod (fderiv ℝ f z)) z := gs.hasFDerivAt.prodMk ds.hasFDerivAt
  exact congrArg (fun A:SpaceTimeModel→L[ℝ]C30RGraphDatum=>A h) d.fderiv

/-- Only the *true height* and its ordinary spatial first and second
derivatives are compactness inputs. Every metric jet, inverse, lapse,
connection and the limiting four-dimensional equation are internal. -/
theorem c30rTrueHeightC2PaysPhysicalPDE
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (hf : c30rOldKillingNormAtBase D p<1) (s : ℕ→ℝ) (u : ℕ→C30RBase H→ℝ) (w : C30RBase H→ℝ)
    (st : Tendsto s atTop (𝓝 0))
    (pre : ∀ᶠ i in atTop,let A:=c30rPhysicalReadout D Q (s i) (u i) p
      0≤s i ∧ s i≤1 ∧ 0<A.2.1 ∧ 0<A.2.2 ∧ c30rScaledPhysicalLapse (s i) A.2.1 A.2.2≤c30rLocalMassRead (s i) A.2.1)
    (old : ∀ᶠ i in atTop,c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p (s i)) (c30rNativeHeight H (u i) p) (c30rModelCenter H p))
    (ht : Tendsto (fun i=>u i p) atTop (𝓝 (w p)))
    (dp : ∀ᶠ i in atTop,DifferentiableAt ℝ (fderiv ℝ (c30rNativeHeight H (u i) p)) (c30rModelCenter H p))
    (dz : DifferentiableAt ℝ (fderiv ℝ (c30rNativeHeight H w p)) (c30rModelCenter H p))
    (sl : Tendsto (fun i=>fderiv ℝ (c30rNativeHeight H (u i) p) (c30rModelCenter H p)) atTop
      (𝓝 (fderiv ℝ (c30rNativeHeight H w p) (c30rModelCenter H p))))
    (hs : Tendsto (fun i=>fderiv ℝ (fderiv ℝ (c30rNativeHeight H (u i) p)) (c30rModelCenter H p)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (c30rNativeHeight H w p)) (c30rModelCenter H p)))) :
    c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p 0) (c30rNativeHeight H w p) (c30rModelCenter H p) ∧
      ∀ a,Tendsto (fun i=>c30rBaseSlope H (u i) p a) atTop (𝓝 (c30rBaseSlope H w p a)) := by
  let x:=c30rModelCenter H p
  let z:=c30rBaseOrigin H p
  let G:=c30rGSharpFromOriginal D Q p
  let f:=fun n=>c30rNativeHeight H (u n) p
  let v:=c30rNativeHeight H w p
  let y:=fun n=>c30rHeightPoint (f n) x
  let b:=c30rHeightPoint v x
  have hz:=c30rBaseOrigin_inside H p
  have ran : ∀ᶠ n in atTop,s n∈Icc (0:ℝ) 1 := pre.mono (fun _ hn=>⟨hn.1,hn.2.1⟩)
  obtain ⟨dif,d0,val,jet⟩:=c30rRealParameterCoefficientJetLimit D Q p z hz hf s st ran
  have mov (n:ℕ) (h:DifferentiableAt ℝ (G (s n)) z) := c30rTrueSharpJetAtGraphHeight D Q p (s n) (f n) x hz h
  have zero:=c30rTrueSharpJetAtGraphHeight D Q p 0 v x hz d0
  obtain ⟨slpre,sl0,slvals,sljet⟩:=c30rGenuineHeightSecondJetsPayAllSpacetimeSlopes f v x dp dz sl hs
  have gb : G 0 b=G 0 z := zero.2.1
  have jb : fderiv ℝ (G 0) b=fderiv ℝ (G 0) z := zero.2.2
  have gc : Tendsto (fun n=>G (s n) (y n)) atTop (𝓝 (G 0 b)) := by
    rw [gb];exact val.congr' (dif.mono (fun n hn=>(mov n hn).2.1.symm))
  have gj (h:SpaceTimeModel) : Tendsto (fun n=>fderiv ℝ (G (s n)) (y n) h) atTop (𝓝 (fderiv ℝ (G 0) b h)) := by
    rw [jb];apply (jet h).congr'
    filter_upwards [dif] with n hn
    have jn : fderiv ℝ (G (s n)) (y n) = fderiv ℝ (G (s n)) z := (mov n hn).2.2
    exact congrArg (fun A:SpaceTimeModel→L[ℝ](Matrix Ix4 Ix4 ℝ)=>A h) jn.symm
  apply c30rPhysicalJetGraphLimit D Q p hf s u w st pre _ (zero.1.prodMk sl0) ht (gc.prodMk_nhds slvals) _
  · filter_upwards [old,dif,slpre] with n eq d a
    exact ⟨(mov n d).1.prodMk a,eq⟩
  · intro a
    have pair := (gj (eAxis a)).prodMk_nhds (sljet (eAxis a))
    change Tendsto (fun n=>fderiv ℝ (c30rMetricSlope (G (s n)) (c30rHeightSlope (f n))) (y n) (eAxis a)) atTop
      (𝓝 (fderiv ℝ (c30rMetricSlope (G 0) (c30rHeightSlope v)) b (eAxis a)))
    rw [c30rReadCombinedJet _ _ _ zero.1 sl0]
    apply pair.congr'
    filter_upwards [dif,slpre] with n d t
    exact (c30rReadCombinedJet _ _ _ (mov n d).1 t _).symm

#print axioms c30rTrueHeightC2PaysPhysicalPDE
end
end EMClassification.Tod4
