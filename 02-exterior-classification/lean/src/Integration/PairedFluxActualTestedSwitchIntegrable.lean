import integration_tod3.PairedFluxActualCompactChartNoBoundary
import integration_tod3.RestActualPhysicalVectorDivergenceProduction

/-! The true weak switched cutoff integrand is a measurable
selection of two continuous compactly supported branches.
Integrability is produced directly on the physical written
volume, including the selected derivative on ties. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

def actual_native_tested_switch_density (h : SpatialCov2) (a b χ : SpaceModel→ℝ)
    (E J : SpaceModel→Tangent) (x : SpaceModel) : ℝ :=
  actualHorizontalChartDensity h x*(χ x*actualNativeSwitchIntrinsicDensity h a b E J x+
    dot (normCutSpatialPartial χ x) (actualNativeSwitchVector a b E J x))

theorem actual_native_tested_switch_density_off_support
    (h : SpatialCov2) (a b χ : SpaceModel→ℝ) (E J : SpaceModel→Tangent)
    (x : SpaceModel) (off : x∉tsupport χ) :
    actual_native_tested_switch_density h a b χ E J x=0 := by
  have e : χ=ᶠ[𝓝 x](fun _=>0) := ((isClosed_tsupport χ).isOpen_compl.eventually_mem off).mono
    (fun _ hy=>image_eq_zero_of_notMem_tsupport hy)
  have D (i : Ix3) : normCutSpatialPartial χ x i=0 := by
    unfold normCutSpatialPartial
    rw [e.fderiv_eq,(hasFDerivAt_const (0:ℝ) x).fderiv]
    rfl
  simp [actual_native_tested_switch_density,e.self_of_nhds,D,dot]

theorem actual_native_tested_switch_density_integrable_global
    (h : SpatialCov2) (H : ∀ i j,ContDiff ℝ ∞ (fun y=>h y i j))
    (sy : ∀ y i j,h y i j=h y j i)
    (positive : ∀ y,0<(h y).det)
    (a b χ : SpaceModel→ℝ) (E J : SpaceModel→Tangent)
    (aS : ContDiff ℝ ∞ a) (bS : ContDiff ℝ ∞ b)
    (χS : ContDiff ℝ ∞ χ) (χK : HasCompactSupport χ)
    (ES : ∀ i,ContDiff ℝ ∞ (fun y=>E y i)) (JS : ∀ i,ContDiff ℝ ∞ (fun y=>J y i)) :
    Measurable (actual_native_tested_switch_density h a b χ E J) ∧
      Integrable (actual_native_tested_switch_density h a b χ E J) := by
  let ρ := actualHorizontalChartDensity h
  let V := actualNativeSwitchVector a b E J
  let densityDiv := fun W : SpaceModel→Tangent=>fun y=>
    ∑ i : Ix3,normCutSpatialPartial (fun z=>ρ z*W z i) y i
  have ρS : ContDiff ℝ ∞ ρ :=
    contDiffOn_univ.mp ((actualMatrix_det_contDiffOn univ h (fun i j=>(H i j).contDiffOn)).sqrt
      (fun x _=>(positive x).ne'))
  have gradC (P : SpaceModel→ℝ) (Ps : ContDiff ℝ ∞ P) (i : Ix3) :
      Continuous (fun y=>normCutSpatialPartial P y i) :=
    ((Ps.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous
  have divC (W : SpaceModel→Tangent) (WS : ∀ i,ContDiff ℝ ∞ (fun y=>W y i)) :
      Continuous (densityDiv W) := continuous_finsetSum _ (fun i _=>gradC _ (ρS.mul (WS i)) i)
  have divR (W : SpaceModel→Tangent) (WS : ∀ i,ContDiff ℝ ∞ (fun y=>W y i)) (y : SpaceModel) :
      densityDiv W y=ρ y*actualHorizontalIntrinsicDivergence h W y := by
    have Eq (i : Ix3) : horizontalSpatialAxis i=endUnitAxis i := by
      apply PiLp.ext
      intro j
      change (if j=i then (1:ℝ) else 0)=(if i=j then 1 else 0)
      by_cases hj : i=j
      · subst j
        rfl
      · rw [ite_eq_right (show j≠i from fun E=>hj E.symm),ite_eq_right hj]
    simpa only [densityDiv,normCutSpatialPartial,Eq] using actualHorizontal_density_divergence_true h W y
      (positive y) (fun i j=>(H i j).differentiable (by simp) y)
      (Filter.Eventually.of_forall (fun z=>Matrix.ext (fun i j=>sy z j i)))
      (fun i=>(WS i).differentiable (by simp) y)
  let G := fun P : SpaceModel→ℝ=>fun y=>
    ρ y*(χ y*dot (normCutSpatialPartial P y) (E y)+dot (normCutSpatialPartial χ y) (V y))+
      χ y*(max (a y) (b y)*densityDiv E y+densityDiv J y)
  have HVC (i : Ix3) : Continuous (fun y=>V y i) := by
    unfold V actualNativeSwitchVector
    exact (((aS.continuous.max bS.continuous).mul (ES i).continuous).add (JS i).continuous)
  have DotC (P : SpaceModel→ℝ) (Ps : ContDiff ℝ ∞ P)
      (W : SpaceModel→Tangent) (WC : ∀ i,Continuous (fun y=>W y i)) :
      Continuous (fun y=>dot (normCutSpatialPartial P y) (W y)) := by
    simp_rw [actual_native_spin_dot_as_sum]
    exact continuous_finsetSum _ (fun i _=>(gradC P Ps i).mul (WC i))
  have GC (P : SpaceModel→ℝ) (Ps : ContDiff ℝ ∞ P) : Continuous (G P) :=
    (ρS.continuous.mul ((χS.continuous.mul (DotC P Ps E (fun i=>(ES i).continuous))).add
      (DotC χ χS V HVC))).add
      (χS.continuous.mul (((aS.continuous.max bS.continuous).mul (divC E ES)).add (divC J JS)))
  have gs (P : SpaceModel→ℝ) : tsupport (G P)⊆tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra bad
    have off : χ=ᶠ[𝓝 x](fun _=>0) := ((isClosed_tsupport χ).isOpen_compl.eventually_mem bad).mono
      (fun _ hy=>image_eq_zero_of_notMem_tsupport hy)
    have d (i : Ix3) : normCutSpatialPartial χ x i=0 := by
      unfold normCutSpatialPartial
      rw [off.fderiv_eq,(hasFDerivAt_const (0:ℝ) x).fderiv]
      rfl
    exact hx (by simp [G,off.self_of_nhds,d,dot])
  have GI (P : SpaceModel→ℝ) (Ps : ContDiff ℝ ∞ P) : Integrable (G P) :=
    (GC P Ps).integrable_of_hasCompactSupport (χK.of_isClosed_subset (isClosed_tsupport (G P)) (gs P))
  let good := {y : SpaceModel | b y≤a y}
  have gm : MeasurableSet good := measurableSet_le bS.continuous.measurable aS.continuous.measurable
  have EQ : actual_native_tested_switch_density h a b χ E J=good.piecewise (G a) (G b) := by
    funext y
    unfold actual_native_tested_switch_density actualNativeSwitchIntrinsicDensity
    by_cases yes : b y≤a y
    · rw [piecewise_eq_of_mem good _ _ yes]
      have dg : actualNativeSwitchScalar a b y=normCutSpatialPartial a y :=
        funext (fun i=>ite_eq_left yes)
      rw [dg]
      unfold G
      rw [divR E ES,divR J JS]
      ring
    · rw [piecewise_eq_of_notMem good _ _ yes]
      have dg : actualNativeSwitchScalar a b y=normCutSpatialPartial b y :=
        funext (fun i=>ite_eq_right yes)
      rw [dg]
      unfold G
      rw [divR E ES,divR J JS]
      ring
  rw [EQ]
  exact ⟨((GC a aS).measurable).piecewise gm ((GC b bS).measurable),
    Integrable.piecewise gm (GI a aS).integrableOn (GI b bS).integrableOn⟩

#print axioms actual_native_tested_switch_density_integrable_global
end
end EMClassification.Tod3.SwitchedFlux
