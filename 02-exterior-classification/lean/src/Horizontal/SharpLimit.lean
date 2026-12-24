import C30RSeatHorizontalSourceClock
import C30RSeatHorizontalPhysicalExhaustion
import Mathlib.Topology.Instances.Matrix

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section

theorem c30rOriginalUnit_of_sharp (g : R4) (T : V4) (ell b : ℝ)
    (u : IsUnit (horizontalSharpMetric g T ell b).det) : IsUnit g.det := by
  let ξ := g *ᵥ T
  let f := sharpNorm g T
  let c := sharpC ell f/(sharpQ ell f)^2
  have factor : horizontalSharpMetric g T ell b=(b • g)*(1-c • rankTerm T ξ) := by
    unfold horizontalSharpMetric horizontalSharpBase
    rw [Matrix.smul_mul,mul_sub,mul_one,Matrix.mul_smul,matrix_mul_rankTerm]
  apply isUnit_iff_ne_zero.mpr
  intro z
  apply (isUnit_iff_ne_zero.mp u)
  rw [factor,Matrix.det_mul,Matrix.det_smul,z]
  simp

theorem c30rSharpUnit_of_original (g : R4) (T : V4) (ell b : ℝ) (u : IsUnit g.det)
    (sy : g.transpose=g) (q : sharpQ ell (sharpNorm g T)≠0) (bp : b≠0) :
    IsUnit (horizontalSharpMetric g T ell b).det := by
  have r := congrArg Matrix.det (horizontalSharpBase_rightInverse g T ell u sy q)
  rw [Matrix.det_mul,Matrix.det_one] at r
  have base : (horizontalSharpBase g T ell).det≠0 := by intro z; rw [z,zero_mul] at r; exact zero_ne_one r
  apply isUnit_iff_ne_zero.mpr
  simp only [horizontalSharpMetric,Matrix.det_smul,smul_eq_mul]
  exact mul_ne_zero (pow_ne_zero _ bp) base

def c30rPRead (A : R4) (p : Ix3→ℝ) : ℝ :=
  0-A 0 0+2*(∑ i:Ix3,A 0 i.succ*p i)-(∑ i:Ix3,∑ j:Ix3,A i.succ j.succ*p i*p j)

theorem c30rActualSlopeAndMetricGivePressureLimit
    (G : ℕ→R4) (G₀ : R4) (p : ℕ→Ix3→ℝ) (p₀ : Ix3→ℝ) (gu : IsUnit G₀.det)
    (gL : Tendsto G atTop (𝓝 G₀)) (pL : ∀ i,Tendsto (fun n=>p n i) atTop (𝓝 (p₀ i))) :
    Tendsto (fun n=>c30rPRead (G n)⁻¹ (p n)) atTop (𝓝 (c30rPRead G₀⁻¹ p₀)) := by
  have ir : (Ring.inverse : ℝ→ℝ)=Inv.inv := funext (fun t=>Ring.inverse_eq_inv t)
  have inv : Tendsto (fun n=>(G n)⁻¹) atTop (𝓝 G₀⁻¹) :=
    (continuousAt_matrix_inv G₀ (by rw [ir]; exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp gu))).tendsto.comp gL
  have e (i j : Ix4) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp inv i) j
  exact ((tendsto_const_nhds.sub (e 0 0)).add (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ
    (fun i _=>(e 0 i.succ).mul (pL i))))).sub (tendsto_finsetSum Finset.univ
      (fun i _=>tendsto_finsetSum Finset.univ (fun j _=>((e i.succ j.succ).mul (pL i)).mul (pL j))))

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem c30rSourceMetricSym (D : RestActualOriginalPhysicalEndReceipt H τ) (p : C30RBase H) (z : SpaceTimeModel) :
    (c30rSourceMetric D p z).transpose=c30rSourceMetric D p z := by
  ext i j; exact actualMetric_symmetry H.g H.lorentz (c30rSourceRoom D p z) _ _

theorem c30rSourceParameterContinuous (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (z : SpaceTimeModel) (hz : c30rInsideSource H p z)
    (hf : -H.g (c30rSourceRoom D p z) (H.T (c30rSourceRoom D p z)) (H.T (c30rSourceRoom D p z))<1) :
    ContinuousAt (fun s=>c30rSourceL D Q p s z) 0 ∧
    ContinuousAt (fun s=>c30rGSharpFromOriginal D Q p s z) 0 := by
  let y := c30rSourceRoom D p z
  let f := -H.g y (H.T y) (H.T y)
  let g := c30rSourceMetric D p z
  have sF : sharpNorm g stationTime=f := c30rSourceMetricClock D p z hz
  have lamC : ContinuousAt c30rSourceLambda 0 := by unfold c30rSourceLambda; fun_prop (disch:=norm_num)
  let A := fun s=>actualPhysicalD H Q.a Q.b Q.ψ s y
  have ac : Continuous A := by unfold A actualPhysicalD actualPhysicalChi denominator; fun_prop
  let q := fun s=>1-c30rSourceLambda s*f
  have qc : ContinuousAt q 0 := continuousAt_const.sub (lamC.mul continuousAt_const)
  have fh : f<1 := hf
  have q0 : q 0≠0 := by simpa [q,c30rSourceLambda] using (sub_pos.mpr fh).ne'
  let l := fun s=>c30rSourceL D Q p s z
  have lc : ContinuousAt l 0 := ac.continuousAt.div qc q0
  have l0 : 0<l 0 := (c30rPhysicalLUniformFloor D Q p z hf).1.trans_le
    ((c30rPhysicalLUniformFloor D Q p z hf).2 0 ⟨le_refl _,zero_le_one⟩).2
  have bC : ContinuousAt (fun s=>l s^(-(2/3):ℝ)*A s) 0 :=
    (lc.rpow_const (Or.inl l0.ne')).mul ac.continuousAt
  let c := fun s=>sharpC (c30rSourceLambda s) f/(q s)^2
  have cc : ContinuousAt c 0 := (lamC.mul (continuousAt_const.sub (lamC.mul continuousAt_const))).div
    (qc.pow 2) (pow_ne_zero _ q0)
  have form (s : ℝ) : c30rGSharpFromOriginal D Q p s z=(l s^(-(2/3):ℝ)*A s) • (g-c s • rankTerm (g *ᵥ stationTime) (g *ᵥ stationTime)) := by
    change (_ • (g-(sharpC (c30rSourceLambda s) (sharpNorm g stationTime)/(sharpQ (c30rSourceLambda s) (sharpNorm g stationTime))^2) • _))=_
    rw [sF]; rfl
  refine ⟨lc,?_⟩
  simp only [form]
  exact bC.smul (continuousAt_const.sub (cc.smul continuousAt_const))

theorem c30rHeight_shift_of_zero (w : SpaceModel→ℝ) (x : SpaceModel) :
    c30rHeightPoint w x=c30rHeightPoint (fun _=>0) x+w x • eAxis 0 := by
  apply actualAxisRepack.injective
  rw [actual_axisRepack_translate]
  simp [c30rHeightPoint]

theorem c30rFixedBaseClockFreeReadout (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (u : C30RBase H→ℝ) :
    let y := c30rModelCenter H p
    let z := c30rHeightPoint (fun _=>0) y
    let v := c30rNativeHeight H u p
    c30rPhysicalReadout D Q s u p=(u p,c30rSourceL D Q p s z,
      c30rPRead (c30rGSharpFromOriginal D Q p s z)⁻¹ (fun i=>fderiv ℝ v y (endUnitAxis i))) := by
  intro y z v
  have hz : c30rInsideSource H p z := by
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    change (actualAxisRepack (c30rHeightPoint _ y)).2∈(extChartAt CutModel p).target
    rw [c30rHeightPoint_spatial]; exact (extChartAt CutModel p).map_source (mem_extChartAt_source p)
  obtain ⟨l,g⟩ := c30rTrueSourceScalarFlow D Q p z hz (v y) s
  have shift := c30rHeight_shift_of_zero v y
  have sl : c30rHeightSlope v (c30rHeightPoint v y)=(fun i=>fderiv ℝ v y (endUnitAxis i)) := by
    funext i
    simp only [c30rHeightSlope,c30rHeightPoint_spatial]
  change (u p,c30rSourceL D Q p s (c30rHeightPoint v y),
    c30rPRead (c30rGSharpFromOriginal D Q p s (c30rHeightPoint v y))⁻¹ (c30rHeightSlope v (c30rHeightPoint v y)))=_
  rw [sl,shift,l,g]

#print axioms c30rSourceParameterContinuous
#print axioms c30rFixedBaseClockFreeReadout
end
end EMClassification.Tod4
