import C30RSeatHorizontalTrueCoefficients

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

def c30rMatrixChart (t : ℝ×C30ROldData) : Matrix Ix4 Ix4 ℝ := Matrix.of (c30rDataG t)

theorem c30rFullChartMatrixSmooth (t : ℝ×C30ROldData) (one : 1+t.1≠0) (den : c30rDataDen t≠0)
    (lp : c30rDataL t≠0) : ContDiffAt ℝ ∞ c30rMatrixChart t := by
  have lam : ContDiffAt ℝ ∞ (fun q:ℝ×C30ROldData=>c30rSourceLambda q.1) t := by
    unfold c30rSourceLambda; fun_prop (disch:=assumption)
  have g (i j : Ix4) : ContDiffAt ℝ ∞ (fun q:ℝ×C30ROldData=>q.2.1 i j) t := by fun_prop
  have dm : ContDiffAt ℝ ∞ c30rDataRealD t := by unfold c30rDataRealD; fun_prop
  have dc : ContDiffAt ℝ ∞ c30rDataDen t := contDiffAt_const.add (lam.mul (g 0 0))
  have lc : ContDiffAt ℝ ∞ c30rDataL t := dm.div dc den
  have b := (lc.rpow_const_of_ne (p:=(-(2/3):ℝ)) lp).mul dm
  apply contDiffAt_pi.mpr; intro i
  apply contDiffAt_pi.mpr; intro j
  exact b.mul ((g i j).sub (((lam.mul (contDiffAt_const.add (lam.mul (g 0 0)))).div (dc.pow 2) (pow_ne_zero _ den)).mul ((g i 0).mul (g j 0))))

theorem c30rPhysicalMatrixSmoothInData (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (z : SpaceTimeModel) (hz : c30rInsideSource H p z)
    (hf : -H.g (c30rSourceRoom D p z) (H.T (c30rSourceRoom D p z)) (H.T (c30rSourceRoom D p z))<1)
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ c30rMatrixChart (s,c30rOldData D Q p z) := by
  let d:=c30rOldData D Q p z
  let r:=c30rSourceRoom D p z
  have c:=c30rSourceClockIsOriginal D p z hz
  have gg : d.1 0 0=H.g r (H.T r) (H.T r) := by
    change H.g r (mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis 0)) (mfderiv STModel STModel (c30rSourceRoom D p) z (eAxis 0))=_
    rw [c]
  have den : c30rDataDen (s,d)=1-c30rSourceLambda s*(-H.g r (H.T r) (H.T r)) := by
    change 1+_*d.1 0 0=_
    rw [gg]; ring
  obtain ⟨a,b⟩:=(c30rPhysicalLUniformFloor D Q p z hf).2 s hs
  have dpos : 0<c30rDataL (s,d) := by
    change 0<c30rDataRealD (s,d)/c30rDataDen (s,d)
    rw [den,c30rDataRealDEqualsOriginal D Q p s z hz]
    exact (c30rPhysicalLUniformFloor D Q p z hf).1.trans_le b
  apply c30rFullChartMatrixSmooth
  · exact (show 0<1+s by linarith only [hs.1]).ne'
  · rw [den];exact a.ne'
  · exact dpos.ne'

theorem c30rRealParameterFderivFormula (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (z : SpaceTimeModel) (hz : c30rInsideSource H p z)
    (hf : -H.g (c30rSourceRoom D p z) (H.T (c30rSourceRoom D p z)) (H.T (c30rSourceRoom D p z))<1) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    let v:=c30rOldData D Q p
    let G:=c30rGSharpFromOriginal D Q p s
    DifferentiableAt ℝ G z ∧ ∀ h:SpaceTimeModel,
      fderiv ℝ G z h=fderiv ℝ c30rMatrixChart (s,v z) (0,fderiv ℝ v z h) := by
  intro v G
  have old := c30rOldDataDifferentiable D Q p z hz
  have sm := c30rPhysicalMatrixSmoothInData D Q p z hz hf s hs
  let J := fun t:SpaceTimeModel=>(s,v t)
  have dJ : HasFDerivAt J ((0:SpaceTimeModel→L[ℝ]ℝ).prod (fderiv ℝ v z)) z := (hasFDerivAt_const s z).prodMk old.hasFDerivAt
  have eq : G=ᶠ[𝓝 z]c30rMatrixChart∘J := by
    filter_upwards [show ∀ᶠ t in 𝓝 z,c30rInsideSource H p t from (c30rInsideSourceOpen H p).mem_nhds hz] with t ht
    ext i j; exact (c30rDataSourceMetricEquation D Q p s t ht i j).symm
  have native := ((sm.differentiableAt (by simp)).hasFDerivAt.comp z dJ).congr_of_eventuallyEq eq
  refine ⟨native.differentiableAt,?_⟩
  intro h
  exact congrArg (fun A : SpaceTimeModel→L[ℝ](Matrix Ix4 Ix4 ℝ)=>A h) native.fderiv

/-- At a fixed orbit chart point, the complete first coefficient jet of
the concrete sharp metric is paid by smooth finite algebra of the
original g,F/potentials. The height and the compactness argument
supply no additional metric or inverse data. -/
theorem c30rRealParameterCoefficientJetLimit (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (z : SpaceTimeModel) (hz : c30rInsideSource H p z)
    (hf : -H.g (c30rSourceRoom D p z) (H.T (c30rSourceRoom D p z)) (H.T (c30rSourceRoom D p z))<1)
    (s : ℕ→ℝ) (st : Tendsto s atTop (𝓝 0)) (inrange : ∀ᶠ n in atTop,s n∈Icc (0:ℝ) 1) :
    let G:=c30rGSharpFromOriginal D Q p
    (∀ᶠ n in atTop,DifferentiableAt ℝ (G (s n)) z) ∧ DifferentiableAt ℝ (G 0) z ∧
      Tendsto (fun n=>G (s n) z) atTop (𝓝 (G 0 z)) ∧
      ∀ h:SpaceTimeModel,Tendsto (fun n=>fderiv ℝ (G (s n)) z h) atTop (𝓝 (fderiv ℝ (G 0) z h)) := by
  intro G
  let v:=c30rOldData D Q p
  have h0 : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_refl _,zero_le_one⟩
  have zero:=c30rRealParameterFderivFormula D Q p z hz hf 0 h0
  have old (n : ℕ) (Hn : s n∈Icc (0:ℝ) 1) := c30rRealParameterFderivFormula D Q p z hz hf (s n) Hn
  refine ⟨inrange.mono (fun n hn=>(old n hn).1),zero.1,((c30rSourceParameterContinuous D Q p z hz hf).2.tendsto.comp st),?_⟩
  intro h
  rw [zero.2 h]
  have arg : Tendsto (fun n=>(s n,v z)) atTop (𝓝 (0,v z)) := st.prodMk_nhds tendsto_const_nhds
  have map := ((c30rPhysicalMatrixSmoothInData D Q p z hz hf 0 h0).continuousAt_fderiv (by simp)).tendsto.comp arg
  have e : Continuous (fun k:(ℝ×C30ROldData)→L[ℝ]Matrix Ix4 Ix4 ℝ=>k (0,fderiv ℝ v z h)) := continuous_id.clm_apply continuous_const
  exact (e.continuousAt.tendsto.comp map).congr' (inrange.mono (fun n hn=>(old n hn).2 h|>.symm))

#print axioms c30rFullChartMatrixSmooth
#print axioms c30rRealParameterCoefficientJetLimit
end
end EMClassification.Tod4
