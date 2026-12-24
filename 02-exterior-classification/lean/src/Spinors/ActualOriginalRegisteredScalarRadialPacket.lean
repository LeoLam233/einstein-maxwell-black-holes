import integration_tod3.SpinActualRegisteredGrowingRadialDerivative
import integration_tod3.SpinActualOneSidedRaysExactElectric
import integration_tod3.SpinActualOneSidedTailPhysicalSourcePrice

/-! The actual same registered end produces the entire real radial
deviation packet of a scalar, including joint measurability with
respect to the true sphere times logarithmic measure. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic PairedGeometry Matrix
open scoped Topology ContDiff BigOperators NNReal ENNReal Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

theorem actual_native_electric_radial_true_vector_continuous_on
    (O : Set SpaceModel) (h : SpatialCov2) (E : SpaceModel→Tangent)
    (H : ∀ j k,ContDiffOn ℝ ∞ (fun x=>h x j k) O)
    (sy : ∀ x∈O,∀ j k,h x j k=h x k j)
    (po : ∀ x∈O,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (Ec : ∀ j,ContinuousOn (fun x=>E x j) O) :
    ContinuousOn (fun y=>actualNativeElectricCoefficient h E y y) O := by
  have C (i j : Ix3) : ContinuousOn (fun x=>actualSpinCoframe (h x) i j) O :=
    ((actual_native_spin_frames_smooth O h H sy po).1 i j).continuousOn
  have X (j : Ix3) : ContinuousOn (fun x : SpaceModel=>x j) O :=
    (PiLp.continuous_apply 2 (fun _ : Ix3=>ℝ) j).continuousOn
  unfold actualNativeElectricCoefficient Matrix.mulVec dotProduct Matrix.transpose
  exact (continuousOn_finsetSum _ (fun j _=>(X j).mul
    (continuousOn_finsetSum _ fun i _=>(C i j).mul (Ec i)))).const_mul 2

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

theorem ActualMarkedOneSidedRays.actual_original_registered_scalar_radial_packet
    {D : ActualSpinEndHeightCover M I} {W : Set M} {E : M→SpaceModel→Tangent}
    (C : ActualMarkedOneSidedRays (A:=A) D W E GraphUnitSphere actualSpinAngularMeasure)
    (p : M) (Cmap : C.map=actualMarkedPolarRayMap A p)
    (u : M→ℝ) (us : restActualSpatialWrittenSmooth A u) (G : M→ℝ)
    (tail : ∀ y : SpaceModel,Real.exp C.s₀≤‖y‖→y∈A.halfWrittenTarget W p)
    (Ec : ∀ i,ContinuousOn (fun y=>E p y i) (A.halfWrittenTarget W p))
    (sy : ∀ y∈(A.chart p).target,∀ i j,A.metric p y i j=A.metric p y j i)
    (po : ∀ y∈(A.chart p).target,∀ V : Tangent,V≠0→0<spinPhysicalQuadratic (A.metric p y) V)
    (slots : ∀ y : SpaceModel,Real.exp C.s₀≤‖y‖→∀ i j,|(‖y‖^2 • A.metric p y) i j|≤2)
    (electric : ∀ a t,C.s₀≤t→
      let y := actualSpinPolarLog (a,t)
      actualNativeElectricCoefficient (A.metric p) (E p) y y=2*C.electric a t)
    (er : ∀ y∈A.halfWrittenTarget W p,G ((A.chart p).symm y)=
      scalarGradError (u ((A.chart p).symm y))
        (actualNativeFrameD (A.metric p) (u ∘ (A.chart p).symm) y) (E p y)) :
    let v := fun a t=>u (C.map (a,t))
    let dv := fun a t=>let y := actualSpinPolarLog (a,t); (fderiv ℝ (u ∘ (A.chart p).symm) y) y
    let r := fun z : GraphUnitSphere×ℝ=>2*dv z.1 z.2-v z.1 z.2*C.electric z.1 z.2
    (∀ a t,t∈Ici C.s₀→HasDerivAt (v a) (dv a t) t) ∧
    (∀ a,ContinuousOn (dv a) (Ici C.s₀)) ∧
    AEStronglyMeasurable (fun z=>(r z)^2)
      (actualSpinAngularMeasure.prod (volume.restrict (Ici C.s₀))) ∧
    ∀ a t,t∈Ici C.s₀→(r (a,t))^2≤18*G (C.map (a,t)) := by
  intro v dv r
  let d := A.chart p
  let O := A.halfWrittenTarget W p
  let J := {z : GraphUnitSphere×ℝ|C.s₀≤z.2}
  have hJ : MeasurableSet J := measurableSet_Ici.preimage measurable_snd
  have T : MapsTo actualSpinPolarLog J O := fun z hz=>tail _ (by
    rw [actual_spinPolarLog_radius]; exact Real.exp_le_exp.mpr hz)
  have native (z : GraphUnitSphere×ℝ) (hz : z∈J) : C.map z=d.symm (actualSpinPolarLog z) := by
    classical
    rw [Cmap]
    unfold actualMarkedPolarRayMap nullAreaChartExtension
    exact piecewise_eq_of_mem _ _ _ (T hz).1
  obtain ⟨P,Q,H⟩ := actual_open_half_registered_scalar_radial_derivative_defect A W p C.s₀
    u us (E p) G C.electric tail sy po slots electric er
  have zc : ContinuousOn (fun z : GraphUnitSphere×ℝ=>v z.1 z.2) J :=
    ((us p).continuousOn.comp actual_spinPolarLog_continuous.continuousOn (fun z hz=>(T hz).1)).congr
      (fun z hz=>congrArg u (native z hz))
  have term := actual_native_electric_radial_true_vector_continuous_on O (A.metric p) (E p)
    (fun i j=>(A.metricSmooth p i j).mono inter_subset_left)
    (fun z hz=>sy z hz.1) (fun z hz=>po z hz.1) Ec
  have ec : ContinuousOn (fun z : GraphUnitSphere×ℝ=>C.electric z.1 z.2) J :=
    (((term.comp actual_spinPolarLog_continuous.continuousOn T).div_const 2)).congr (fun z hz=>by
      have ex := electric z.1 z.2 hz
      dsimp at ex ⊢
      rw [ex]
      ring)
  have rc : ContinuousOn (fun z=>(r z)^2) J := ((Q.const_mul 2).sub (zc.mul ec)).pow 2
  let ν := actualSpinAngularMeasure.prod (volume.restrict (Ici C.s₀))
  have Jae : ∀ᵐ z ∂ν,z∈J :=
    (Measure.ae_prod_mem_iff_ae_ae_mem hJ).2 (Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ici)
  have rM : AEStronglyMeasurable (fun z=>(r z)^2) ν := by
    let w := J.piecewise (fun z=>(r z)^2) (fun _=>0)
    have wm : Measurable w := rc.measurable_piecewise continuous_const.continuousOn hJ
    exact wm.aestronglyMeasurable.congr (Jae.mono fun z hz=>piecewise_eq_of_mem _ _ _ hz)
  refine ⟨?_,?_,rM,?_⟩
  · intro a t ht
    simpa only [v,Cmap] using P a t ht
  · intro a
    exact Q.comp ((continuous_const : Continuous fun _ : ℝ=>a).prodMk continuous_id).continuousOn
      (fun _ h=>h)
  · intro a t ht
    simpa only [r,v,Cmap] using H a t ht

#print axioms actual_native_electric_radial_true_vector_continuous_on
#print axioms ActualMarkedOneSidedRays.actual_original_registered_scalar_radial_packet
end
end EMClassification.Tod3.SpinEnd
