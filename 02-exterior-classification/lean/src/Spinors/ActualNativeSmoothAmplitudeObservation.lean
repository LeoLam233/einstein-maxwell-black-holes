import integration_tod3.SpinActualVanishingSmoothScalarObservation
import integration_tod3.SpinActualNativeArbitraryWeightedCurrent
import integration_tod3.SpinActualNativePointwiseNull

/-! C30R compact Dirac tests, in an actual open spatial chart.
The observed derivatives are the same Cholesky-frame derivatives
and the same fourth-root amplitude used in the scalar identity. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinRegularization PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_native_frameD_regularizer_chain
    (h : SpatialCov2) (z : SpaceModel→Spin) (τ : SpaceModel→ℝ) (x : SpaceModel)
    (zd : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) (τd : DifferentiableAt ℝ τ x)
    (p : 0<τ x) (i : Ix3) :
    let U := fun y=>sqSpin (z y)
    let v := actualNativeRegSpinF z τ
    actualNativeFrameD h U x i+2*τ x*actualNativeFrameD h τ x i=
      4*(v x)^3*actualNativeFrameD h v x i := by
  intro U v
  obtain ⟨A,B⟩ := actual_native_frame_regularizer_gradient h z τ x zd τd p
  rw [←actual_native_ortho_norm_covector h z x zd] at A
  have C := congrFun A i
  change actualNativeFrameD h U x i=
    4*(v x)^4*(actualNativeFrameTheta h z τ x) i-2*τ x*actualNativeFrameD h τ x i at C
  have D := congrFun B i
  change actualNativeFrameD h v x i=v x*(actualNativeFrameTheta h z τ x) i at D
  rw [C,D]
  ring

theorem actual_native_smooth_gradient_slot_continuousOn
    {O : Set SpaceModel} (Oo : IsOpen O) (h : SpatialCov2) (q : SpaceModel→ℝ)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) O)
    (sy : ∀ y∈O,∀ a b,h y a b=h y b a)
    (po : ∀ y∈O,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (Q : ContDiffOn ℝ ∞ q O) (i : Ix3) :
    ContinuousOn (fun y=>actualNativeFrameD h q y i) O := by
  obtain ⟨_,T⟩ := actual_native_spin_frames_smooth O h H sy po
  have C := Q.continuousOn_fderiv_of_isOpen Oo (by simp : (1:ℕ∞ω)≤∞)
  have D (j : Ix3) : ContinuousOn (fun y=>(fderiv ℝ q y) (endUnitAxis j)) O :=
    C.clm_apply continuousOn_const
  change ContinuousOn (fun y=>∑ j : Ix3,actualSpinFrame (h y) j i*
    (fderiv ℝ q y) (endUnitAxis j)) O
  exact continuousOn_finsetSum Finset.univ (fun j _=>(T j i).continuousOn.mul (D j))

theorem actual_native_compact_flux_controls_original_smooth_squared_amplitude
    {O : Set SpaceModel} (Oo : IsOpen O) (h : SpatialCov2)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) O)
    (sy : ∀ y∈O,∀ a b,h y a b=h y b a)
    (po : ∀ y∈O,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (ξ : SpaceModel→Spin) (ψ : ℕ→SpaceModel→Spin) (τ : ℕ→SpaceModel→ℝ)
    (ξs : ∀ a,ContDiffOn ℝ ∞ (fun y=>ξ y a) O)
    (ψs : ∀ n a,ContDiffOn ℝ ∞ (fun y=>ψ n y a) O)
    (τs : ∀ n,ContDiffOn ℝ ∞ (τ n) O) (τp : ∀ n y,y∈O→0<τ n y)
    (germs : ∀ y∈O,∀ᶠ n in atTop,ψ n=ᶠ[𝓝 y]ξ)
    (τlim : ∀ y∈O,Tendsto (fun n=>τ n y) atTop (𝓝 0))
    (τDlim : ∀ y∈O,∀ i,Tendsto (fun n=>actualNativeFrameD h (τ n) y i) atTop (𝓝 0))
    (E : SpaceModel→Tangent) (Es : ∀ i,ContinuousOn (fun y=>E y i) O)
    (μ : Measure O) [μ.IsOpenPosMeasure] :
    let v := fun n=>actualNativeRegSpinF (ψ n) (τ n)
    let r := fun n (y : O)=>sq3 ((2:ℝ) • actualNativeFrameD h (v n) y-(v n y) • E y)
    (∀ n,Integrable (r n) μ) →
    Tendsto (fun n=>∫ x,r n x ∂μ) atTop (𝓝 0) →
    ∀ y∈O,actualNativeFrameD h (fun z=>sqSpin (ξ z)) y=(2*sqSpin (ξ y)) • E y := by
  intro v r rI rL y hy
  let U := fun z=>sqSpin (ξ z)
  let u := fun n z=>sqSpin (ψ n z)
  have Us : ContDiffOn ℝ ∞ U O :=
    actual_native_hRe_components_smooth O ξ ξ ξs ξs
  have us (n : ℕ) : ContDiffOn ℝ ∞ (u n) O :=
    actual_native_hRe_components_smooth O (ψ n) (ψ n) (ψs n) (ψs n)
  have vs (n : ℕ) : ContDiffOn ℝ ∞ (v n) O := by
    have hh : ContDiffOn ℝ ∞ (fun x=>u n x+(τ n x)^2) O := (us n).add ((τs n).pow 2)
    have P (x : SpaceModel) (hx : x∈O) : 0<u n x+(τ n x)^2 :=
      add_pos_of_nonneg_of_pos (actual_sqSpin_nonneg _) (sq_pos_of_pos (τp n x hx))
    have h1 := hh.sqrt (fun x hx=>(P x hx).ne')
    exact h1.sqrt (fun x hx=>(Real.sqrt_pos.2 (P x hx)).ne')
  have vM (n : ℕ) : AEStronglyMeasurable (fun x : O=>v n x) μ :=
    (vs n).continuousOn.domRestrict.aestronglyMeasurable
  funext i
  let e := fun x : O=>E x i
  let a := fun x : O=>actualNativeFrameD h U x i
  let b := fun n (x : O)=>actualNativeFrameD h (u n) x i
  let d := fun n (x : O)=>actualNativeFrameD h (τ n) x i
  let c := fun n (x : O)=>actualNativeFrameD h (v n) x i
  let q := fun n (x : O)=>2*c n x-v n x*e x
  have eC : Continuous e := (Es i).domRestrict
  have aC : Continuous a := (actual_native_smooth_gradient_slot_continuousOn Oo h U H sy po Us i).domRestrict
  have cC (n : ℕ) : Continuous (c n) :=
    (actual_native_smooth_gradient_slot_continuousOn Oo h (v n) H sy po (vs n) i).domRestrict
  have ug (x : O) : ∀ᶠ n in atTop,u n x=U x :=
    (germs x x.property).mono (fun n N=>congrArg sqSpin N.eq_of_nhds)
  have bg (x : O) : ∀ᶠ n in atTop,b n x=a x := by
    filter_upwards [germs x x.property] with n E
    have ab : u n=ᶠ[𝓝 (x:SpaceModel)] U := E.mono (fun _ E=>congrArg sqSpin E)
    unfold b a actualNativeFrameD normCutSpatialPartial
    rw [ab.fderiv_eq]
  have Ch (n : ℕ) (x : O) : b n x+2*τ n x*d n x=4*(v n x)^3*c n x := by
    apply actual_native_frameD_regularizer_chain h (ψ n) (τ n) (x:SpaceModel)
    · intro a
      exact (((ψs n a) _ x.property).contDiffAt (Oo.mem_nhds x.property)).differentiableAt (by simp)
    · exact (((τs n) _ x.property).contDiffAt (Oo.mem_nhds x.property)).differentiableAt (by simp)
    · exact τp n _ x.property
  have qr (n : ℕ) (x : O) : (q n x)^2≤r n x := by
    let T := (2:ℝ) • actualNativeFrameD h (v n) x-(v n x) • E x
    change (T i)^2≤sq3 T
    unfold sq3 dot3
    fin_cases i
    · change (T 0)^2≤_
      nlinarith only [sq_nonneg (T 1),sq_nonneg (T 2)]
    · change (T 1)^2≤_
      nlinarith only [sq_nonneg (T 0),sq_nonneg (T 2)]
    · change (T 2)^2≤_
      nlinarith only [sq_nonneg (T 0),sq_nonneg (T 1)]
  have qI (n : ℕ) : Integrable (fun x=>(q n x)^2) μ := by
    have Cn : AEStronglyMeasurable (q n) μ :=
      ((cC n).aestronglyMeasurable.const_mul 2).sub ((vM n).mul eC.aestronglyMeasurable)
    exact (rI n).mono' (Cn.pow 2) (Eventually.of_forall fun x=>
      (Real.norm_of_nonneg (sq_nonneg (q n x))).le.trans (qr n x))
  have qL : Tendsto (fun n=>∫ x,(q n x)^2 ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds rL
      (Eventually.of_forall fun n=>integral_nonneg (fun _=>sq_nonneg _)) ?_
    exact Eventually.of_forall (fun n=>integral_mono (qI n) (rI n) (qr n))
  exact actual_same_compact_smooth_amplitude_one_differential
    (μ:=μ) (fun x=>U x) a e (fun n x=>u n x) (fun n x=>τ n x) b d c
    Us.continuousOn.domRestrict aC eC (fun _ _=>actual_sqSpin_nonneg _) ug bg
    (fun x=>τlim x x.property) (fun x=>τDlim x x.property i)
    (fun n=>(us n).continuousOn.domRestrict.aestronglyMeasurable)
    (fun n=>(τs n).continuousOn.domRestrict.aestronglyMeasurable) Ch qI qL ⟨y,hy⟩

#print axioms actual_native_frameD_regularizer_chain
#print axioms actual_native_smooth_gradient_slot_continuousOn
#print axioms actual_native_compact_flux_controls_original_smooth_squared_amplitude
end
end EMClassification.Tod3.SpinClifford