
import C30RTod5TheSameErnstScalarsGiveTheActualContactMassAndKillingNormWithoutSeparatePotentialInputs
import C30RSeatHorizontalRegisteredGerm
import C30RSeatHorizontalGraphGaugeJets
import C30RSeatHorizontalClockNorm
import C30RSeatHorizontalLapseSpatialJet

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- The physical contact mass on the original product is the same L
that enters the true pressure estimate. Its restriction to a height
keeps the actual original graph event at every point. -/
def c30rTod5MeasuredContactMass (D : RestActualOriginalPhysicalEndReceipt H τ)
    (Q : ActualNormalizedErnstPotentials H) (p : C30RBase H)
    (s : ℝ) (w : SpaceModel→ℝ) (b : SpaceModel) : ℝ :=
  c30rLocalMassRead s (c30rSourceL D Q p s (c30rHeightPoint w b))

/-- The two scalar potentials which physically differentiate to the
two rotated fields determine both m and the *same* normalized Killing
length on a full native germ. Rewriting by the original box reads the
genuine Ernst norm, not an independent lapse or mass coefficient. -/
theorem c30rTod5_the_true_original_contact_mass_and_clock_length_are_the_same_native_Ernst_germs
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (z : SpaceTimeModel)
    (hz : c30rInsideSource H p z) (hf : c30rOriginalF H (c30rSourceRoom D p z)<1)
    {q : H.outside} (W : ActualAffinePhysicalBox H q) (l : SpaceTimeModel→V4)
    (F : SpaceTimeModel→SpaceTimeModel) (good : W.c30rPrimitive Q s l)
    (st : ∀ i,translationInvariantOn (eAxis 0) (fun x=>l x i) W.dom)
    (fs : ContDiffAt ℝ ∞ F z)
    (time : ∀ (x : SpaceTimeModel) (t : ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (phys : ∀ᶠ x in 𝓝 z,F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x) :
    let t := Real.arccos s
    let a := Real.sqrt (1-s^2)
    let p₁ := fun x=>writtenAngleQFirst (W.c30rU Q (F x)) (W.originalPhi Q.a Q.b (F x)) t
    let p₂ := fun x=>writtenAngleQSecond (W.c30rU Q (F x)) t
    let g := c30rSourceRankField D Q p s (c30rReadOne F l)
    (fun x=>1-(p₂ x).re-((p₁ x).re^2+(p₁ x).im^2)/2)=ᶠ[𝓝 z]
      (fun x=>c30rLocalMassRead s (c30rSourceL D Q p s x)) ∧
    ∀ᶠ x in 𝓝 z,Complex.normSq (p₂ x)+Complex.normSq (p₁ x)-1=
      -chartB g x (a • eAxis 0) (a • eAxis 0) := by
  intro t a p₁ p₂ g
  obtain ⟨norm,_,_⟩:=c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s z W l good st F fs time phys
  have f₂ : ContDiffAt ℝ 2 F z := fs.of_le (by norm_num)
  have dif : ∀ᶠ x in 𝓝 z,DifferentiableAt ℝ F x :=
    (f₂.eventually (by norm_num)).mono (fun _ d=>d.differentiableAt (by norm_num))
  have inner : ∀ᶠ x in 𝓝 z,∀ᶠ y in 𝓝 x,
      c30rOriginalBoxRead W (F y)=c30rSourceRoom D p y :=
    eventually_eventually_nhds.mpr (phys.mono (fun _ ok=>ok.2))
  have facts : ∀ᶠ y in 𝓝 z,
      (1-(p₂ y).re-((p₁ y).re^2+(p₁ y).im^2)/2=
        c30rLocalMassRead s (c30rSourceL D Q p s y)) ∧
      (Complex.normSq (p₂ y)+Complex.normSq (p₁ y)-1= -chartB g y (a • eAxis 0) (a • eAxis 0)) := by
    filter_upwards [c30rWholeOriginalChamberNear D Q p z hz hf,phys,norm,dif,inner]
      with y ch hit ny dy localEq
    let u := F y
    let f := c30rOriginalF H (c30rSourceRoom D p y)
    let δ := actualPhysicalD H Q.a Q.b Q.ψ s (c30rSourceRoom D p y)
    let d := registeredAngleD (W.c30rU Q) t u
    have pe:=c30rPhysicalDenominator_interval_floor Q s hs.1 hs.2 _
      (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q _ ch.2)
    have δp : 0<δ := (sq_pos_of_pos pe.1).trans_le pe.2.2.1
    have de : d=δ :=
      (c30rRegisteredDOnPhysicalFiber W Q u hit.1 s hs).trans
        (congrArg (actualPhysicalD H Q.a Q.b Q.ψ s) hit.2)
    have χ : chiAngle (W.c30rU Q u) t≠0 := by
      intro zero
      rw [←de] at δp
      change 0<Complex.normSq (chiAngle (W.c30rU Q u) t) at δp
      rw [zero,map_zero] at δp
      exact (lt_irrefl 0 δp)
    have pull := c30rActualSourceRoomOldMetricIsGaugePull D p y ch.1 W F dy hit.1 localEq
    have ft : fderiv ℝ F y (eAxis 0)=eAxis 0 := c30rTimeAffineClockColumn F time y dy
    have r : c30rSourceMetric D p y 0 0=W.metric u 0 0 := by
      rw [pull,actual_coordinatePull_chartB F W.metric y dy,ft,chartB_axes]
    have g0 : -c30rSourceMetric D p y 0 0=f := by
      calc
        _ = sharpNorm (c30rSourceMetric D p y) stationTime := by
          simp [sharpNorm,stationTime,Matrix.mulVec,dotProduct,ite_mul,mul_ite]
        _ = f := c30rSourceMetricClock D p y ch.1
    have fe : 1-2*(W.c30rU Q u).re+Complex.normSq (W.originalPhi Q.a Q.b u)=f := by
      calc
        _=stationaryNorm (W.metric u) stationTime := (W.originalErnst_norm Q.a Q.b Q.ψ u).symm
        _=_ := by rw [actual_norm_stationTime_is_coordinate,←r,g0]
    have law := c30rTod5_the_same_ernst_coefficients_pay_the_real_contact_mass_and_the_shifted_killing_length
      (W.c30rU Q u) (W.originalPhi Q.a Q.b u) s hs χ
    have sqp : (p₁ y).re^2+(p₁ y).im^2=Complex.normSq (p₁ y) := by
      rw [Complex.normSq_apply]
      ring
    have den : 1-c30rSourceLambda s*f≠0 :=
      ((sharp_parameters_positive _ _ (c30rLambda_price s hs).1 (c30rLambda_price s hs).2 ch.2).1).ne'
    have a2 : a^2=1-s^2 := Real.sq_sqrt (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (show 0≤1+s by linarith only [hs.1])])
    constructor
    · rw [sqp]
      calc
        _=(1+s)^2*(1-c30rSourceLambda s*f)/(2*δ) := by
          change 1-(p₂ y).re-Complex.normSq (p₁ y)/2=
            (1+s)^2*(1-c30rSourceLambda s*f)/(2*δ)
          have eq := law.1
          change 1-(p₂ y).re-Complex.normSq (p₁ y)/2=
            (1+s)^2*(1-c30rSourceLambda s*(1-2*(W.c30rU Q u).re+
              Complex.normSq (W.originalPhi Q.a Q.b u)))/(2*d) at eq
          rwa [fe,de] at eq
        _=_ := by
          change (1+s)^2*(1-c30rSourceLambda s*f)/(2*δ)=
            (1+s)^2/(2*(δ/(1-c30rSourceLambda s*f)))
          field_simp [den,δp.ne']
    · calc
        _=a^2*f/δ := by
          have eq := law.2.1
          change Complex.normSq (p₂ y)+Complex.normSq (p₁ y)-1=
            a^2*(1-2*(W.c30rU Q u).re+Complex.normSq (W.originalPhi Q.a Q.b u))/d at eq
          rwa [fe,de] at eq
        _=_ := by
          rw [a2]
          exact (c30rRankedKillingClockReadsTheVerySameOldOriginalNorm D Q p s hs
            (c30rReadOne F l) y ch.1 ch.2 ny).symm
  exact ⟨facts.mono (fun _ h=>h.1),facts.mono (fun _ h=>h.2)⟩

/-- Restriction differentiates this same mass in every physical
horizontal column: its clock derivative is zero by the genuine
stationary group, even when the primitive itself contributes a
nonzero vertical correction to the column. -/
theorem c30rTod5_the_same_true_contact_mass_derivative_uses_the_actual_graph_lift_on_every_horizontal_column
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s∈Icc (0:ℝ) 1)
    (w : SpaceModel→ℝ) (b : SpaceModel) (wd : DifferentiableAt ℝ w b)
    (v : SpaceTimeModel→V4) (hz : c30rInsideSource H p (c30rHeightPoint w b))
    (hf : c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1) :
    let z := c30rHeightPoint w b
    let m := fun y=>c30rLocalMassRead s (c30rSourceL D Q p s y)
    let M := c30rTod5MeasuredContactMass D Q p s w
    DifferentiableAt ℝ m z ∧ DifferentiableAt ℝ M b ∧ 0<M b ∧
    ∀ i : Ix3,fderiv ℝ m z (c30rNativeHorizontalGraphColumn D Q p s v w z i)=
      fderiv ℝ M b (endUnitAxis i) := by
  intro z m M
  let I := c30rHeightPoint w
  let L := c30rSourceL D Q p s
  have iD : DifferentiableAt ℝ I b :=
    actualAxisRepack.symm.toContinuousLinearMap.differentiableAt.comp b (wd.prodMk differentiableAt_id)
  have ld : DifferentiableAt ℝ L z := c30rGlobalLInTrueRoomDifferentiable D Q p s hs z hz hf
  have lp : 0<L z := c30rTrueGlobalLPositive Q s hs _ hf
  have numD : DifferentiableAt ℝ (fun _ : SpaceTimeModel=>(1+s)^2) z := differentiableAt_const _
  let den : SpaceTimeModel→ℝ := fun y=>(2:ℝ)*L y
  have denD : DifferentiableAt ℝ den z :=
    (differentiableAt_const (2:ℝ) : DifferentiableAt ℝ (fun _ : SpaceTimeModel=>(2:ℝ)) z).mul ld
  have den0 : den z≠0 := mul_ne_zero (by norm_num) lp.ne'
  have invScalar : DifferentiableAt ℝ (fun r : ℝ=>r⁻¹) (den z) := differentiableAt_inv den0
  have invWritten : DifferentiableAt ℝ (fun y : SpaceTimeModel=>(den y)⁻¹) z := invScalar.comp z denD
  have prodD : DifferentiableAt ℝ (fun y : SpaceTimeModel=>(1+s)^2*(den y)⁻¹) z :=
    numD.mul invWritten
  have md : DifferentiableAt ℝ m z := by
    change DifferentiableAt ℝ (fun y : SpaceTimeModel=>(1+s)^2/(den y)) z
    simpa only [div_eq_mul_inv] using prodD
  have St : m∘normChartLine z (eAxis 0)=ᶠ[𝓝 (0:ℝ)]fun _=>m z :=
    Filter.Eventually.of_forall (fun t=>congrArg (c30rLocalMassRead s)
      (c30rTrueSourceScalarFlow D Q p z hz t s).1)
  have zero : fderiv ℝ m z (eAxis 0)=0 :=
    (norm_chart_line_differentiates m (eAxis 0) md).unique ((hasDerivAt_const (0:ℝ) (m z)).congr_of_eventuallyEq St)
  have pos : 0<M b := by
    change 0<(1+s)^2/(2*L z)
    exact div_pos (sq_pos_of_pos (by linarith only [hs.1])) (mul_pos (by norm_num) lp)
  have outD : HasFDerivAt m (fderiv ℝ m z) (I b) := md.hasFDerivAt
  have inD : HasFDerivAt I (fderiv ℝ I b) b := iD.hasFDerivAt
  have composed : DifferentiableAt ℝ (m∘I) b := (outD.comp b inD).differentiableAt
  refine ⟨md,composed,pos,?_⟩
  intro i
  let e := c30rNativeHorizontalGraphColumn D Q p s v w z i
  have same : ∃ κ:ℝ,e=fderiv ℝ I b (endUnitAxis i)+κ • eAxis 0 := by
    rw [c30rTrueTangentColumnOfHeight w b wd i]
    exact ⟨_,rfl⟩
  obtain ⟨κ,he⟩:=same
  change fderiv ℝ m z e=fderiv ℝ (m∘I) b (endUnitAxis i)
  rw [fderiv_comp b md iD,ContinuousLinearMap.comp_apply,he,map_add,map_smul,zero,smul_zero,add_zero]

#print axioms c30rTod5_the_true_original_contact_mass_and_clock_length_are_the_same_native_Ernst_germs
#print axioms c30rTod5_the_same_true_contact_mass_derivative_uses_the_actual_graph_lift_on_every_horizontal_column
end
end EMClassification.Tod4
