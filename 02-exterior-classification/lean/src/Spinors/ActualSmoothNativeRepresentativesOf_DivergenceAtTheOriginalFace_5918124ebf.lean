import integration_tod3.SpinActualTheRealCompactSeamUsesFiniteCrossingNativeChartsAndNoTestSpecificFieldExtension
import integration_tod3.RestActualPhysicalVectorDivergenceProduction

/-! For a genuine crossing chart, local smooth representatives of
the *original traces*, agreeing on the inward overlap, already
produce the needed jet and divergence traces. No separate
regularity assumptions on the switch or on a reflected field. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_native_partial_is_continuous_on_the_open_written_representative_room
    (W : Set SpaceModel) (Wo : IsOpen W) (u : SpaceModel→ℝ)
    (us : ContDiffOn ℝ ∞ u W) (i : Ix3) :
    ContinuousOn (fun y=>normCutSpatialPartial u y i) W :=
  ((us.fderiv_of_isOpen Wo (by simp : ∞+1≤∞)).clm_apply
    (g:=fun _=>endUnitAxis i) contDiffOn_const).continuousOn

theorem actual_the_native_intrinsic_divergence_of_the_inward_representative_is_continuous_in_its_one_true_seam_chart
    (p : M) (W : Set SpaceModel) (Wo : IsOpen W) (Wt : W⊆(A.chart p).target)
    (sy : ∀ y∈W,(A.metric p y).transpose=A.metric p y)
    (V : SpaceModel→Tangent) (vs : ∀ i,ContDiffOn ℝ ∞ (fun y=>V y i) W) :
    ContinuousOn (actualHorizontalIntrinsicDivergence (A.metric p) V) W := by
  let h := A.metric p
  let ρ := actualHorizontalChartDensity h
  have U (i k : Ix3) : ContDiffOn ℝ ∞ (fun y=>h y i k) W := (A.metricSmooth p i k).mono Wt
  have den : ContDiffOn ℝ ∞ ρ W :=
    (actualMatrix_det_contDiffOn _ _ U).sqrt (fun y hy=>(A.metricPositive p y (Wt hy)).ne')
  have G (i : Ix3) : ContinuousOn (fun y=>normCutSpatialPartial (fun z=>ρ z*V z i) y i) W :=
    actual_native_partial_is_continuous_on_the_open_written_representative_room W Wo _ (den.mul (vs i)) i
  have C := (continuousOn_finsetSum Finset.univ (fun i _=>G i)).div den.continuousOn
    (fun y hy=>(Real.sqrt_pos.mpr (A.metricPositive p y (Wt hy))).ne')
  refine C.congr (fun y hy=>?_)
  have dh (i j : Ix3) := (((U i j) y hy).contDiffAt (Wo.mem_nhds hy)).differentiableAt (by simp)
  have dv (i : Ix3) := (((vs i) y hy).contDiffAt (Wo.mem_nhds hy)).differentiableAt (by simp)
  have H := actualHorizontal_density_divergence_true h V y (A.metricPositive p y (Wt hy)) dh
    ((Wo.eventually_mem hy).mono sy) dv
  have axes (i : Ix3) : horizontalSpatialAxis i=endUnitAxis i := by
    apply PiLp.ext
    intro k
    change (if k=i then (1:ℝ) else 0)=(if i=k then 1 else 0)
    by_cases e : i=k <;> simp [e,eq_comm]
  change actualHorizontalIntrinsicDivergence h V y=
    (∑ i : Ix3,normCutSpatialPartial (fun z=>ρ z*V z i) y i)/ρ y
  rw [show (∑ i : Ix3,normCutSpatialPartial (fun z=>ρ z*V z i) y i)=ρ y*actualHorizontalIntrinsicDivergence h V y from by
    simpa only [normCutSpatialPartial,axes,ρ] using H]
  exact (mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (A.metricPositive p y (Wt hy))).ne').symm

def actualNativeInwardTraceBookFromTheTrueOriginalSmoothRepresentatives
    (d : M→ℝ) (j : M→SpaceModel) (p : M) (B : Set M) (K W : Set SpaceModel)
    (Kc : IsCompact K) (KW : K⊆W) (Wo : IsOpen W) (Wt : W⊆(A.chart p).target)
    (sy : ∀ y∈W,(A.metric p y).transpose=A.metric p y)
    (read : ∀ x∈B,x∈(A.chart p).source ∧ A.chart p x∈K)
    (a b : SpaceModel→ℝ) (E J : SpaceModel→Tangent)
    (as : ContDiffOn ℝ ∞ a W) (bs : ContDiffOn ℝ ∞ b W)
    (es : ∀ i,ContDiffOn ℝ ∞ (fun y=>E y i) W) (js : ∀ i,ContDiffOn ℝ ∞ (fun y=>J y i) W)
    (dr : ∀ x∈B,d x=actualNativeSwitchIntrinsicDensity (A.metric p) a b E J (A.chart p x))
    (jr : ∀ x∈B,∀ i,((fderiv ℝ (A.transition x p) (A.chart x x)) (j x)) i=
      actualNativeSwitchVector a b E J (A.chart p x) i) :
    ActualOriginalCompactInwardChartTraces A d j p where
  band := B
  closedBand := K
  compact := Kc
  chart := KW.trans Wt
  inwardRead := read
  a := a
  b := b
  E := E
  J := J
  da := fun i y=>normCutSpatialPartial a y i
  db := fun i y=>normCutSpatialPartial b y i
  divE := actualHorizontalIntrinsicDivergence (A.metric p) E
  divJ := actualHorizontalIntrinsicDivergence (A.metric p) J
  cA := as.continuousOn.mono KW
  cB := bs.continuousOn.mono KW
  cE := fun i=>(es i).continuousOn.mono KW
  cJ := fun i=>(js i).continuousOn.mono KW
  cDa := fun i=>(actual_native_partial_is_continuous_on_the_open_written_representative_room W Wo a as i).mono KW
  cDb := fun i=>(actual_native_partial_is_continuous_on_the_open_written_representative_room W Wo b bs i).mono KW
  cDivE := (actual_the_native_intrinsic_divergence_of_the_inward_representative_is_continuous_in_its_one_true_seam_chart p W Wo Wt sy E es).mono KW
  cDivJ := (actual_the_native_intrinsic_divergence_of_the_inward_representative_is_continuous_in_its_one_true_seam_chart p W Wo Wt sy J js).mono KW
  dRead := dr
  jRead := jr
  jetRead := fun _ _ _=>⟨rfl,rfl⟩
  divergenceRead := fun _ _=>⟨rfl,rfl⟩

#print axioms actual_the_native_intrinsic_divergence_of_the_inward_representative_is_continuous_in_its_one_true_seam_chart
#print axioms actualNativeInwardTraceBookFromTheTrueOriginalSmoothRepresentatives
end
end EMClassification.Tod3.SwitchedFlux
