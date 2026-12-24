import integration_tod3.SpinActualMollificationL1
import integration_tod3.SpinActualCubeUniformSobolev
import integration_tod3.SpinActualSpaceCubeVolume

/-! A zero-extension compact chart coefficient with its three genuine
iterated weak partials has a continuous representative. The original
mollifications converge uniformly to it, and the representative is
identified with the same almost-everywhere coefficient. -/
namespace EMClassification.Tod3.SpinWeak

open Set Filter MeasureTheory ContinuousLinearMap SpinCompactness
open scoped Topology ContDiff Convolution
noncomputable section

theorem uniformReal_complete {X : Type*} (f : ℕ→X→ℝ)
    (C : ∀ ε : ℝ,0<ε→∃ N : ℕ,∀ n≥N,∀ m≥N,∀ x,dist (f n x) (f m x)<ε) :
    ∃ q : X→ℝ,TendstoUniformly f q atTop := by
  have cp (x : X) : CauchySeq (fun n=>f n x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := C ε hε
    exact ⟨N,fun n hn m hm=>hN n hn m hm x⟩
  choose q hq using fun x=>cauchySeq_tendsto_of_complete (cp x)
  refine ⟨q,Metric.tendstoUniformly_iff.mpr (fun ε hε=>?_ )⟩
  obtain ⟨N,hN⟩ := C (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn x
  have L := (tendsto_const_nhds (x:=f n x) (f:=atTop)).dist (hq x)
  have W : dist (f n x) (q x)≤ε/2 :=
    le_of_tendsto L ((eventually_ge_atTop N).mono (fun m hm=>(hN n hn m hm x).le))
  exact (dist_comm _ _).trans_lt (W.trans_lt (half_lt_self hε))

theorem chartDirectional_sub {f g : CubePoint→ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (v : CubePoint) :
    chartDirectional v (f-g)=chartDirectional v f-chartDirectional v g := by
  funext x
  unfold chartDirectional
  rw [fderiv_sub (hf x) (hg x)]
  rfl

instance actualCubeLebesgue_isAddHaarMeasure : cubeLebesgue.IsAddHaarMeasure := by
  rw [←actual_spaceCubeCL_preserves_volume.map_eq]
  exact actualSpaceCubeCL.isAddHaarMeasure_map (volume : Measure SpaceModel)

theorem cube_bump_smooth {φ : ContDiffBump (0 : CubePoint)} :
    ContDiff ℝ ∞ (φ.normed cubeLebesgue) := φ.contDiff_normed

theorem cube_bump_compact {φ : ContDiffBump (0 : CubePoint)} :
    HasCompactSupport (φ.normed cubeLebesgue) := by
  change IsCompact (tsupport (φ.normed cubeLebesgue))
  rw [φ.tsupport_normed_eq]
  exact isCompact_closedBall _ _

theorem smooth_cube_mollification (φ : ContDiffBump (0 : CubePoint)) (u : CubePoint→ℝ)
    (i : Integrable u cubeLebesgue) :
    ContDiff ℝ ∞ (realMollification cubeLebesgue (φ.normed cubeLebesgue) u) :=
  cube_bump_compact.contDiff_convolution_right (lsmul ℝ ℝ) i.locallyIntegrable cube_bump_smooth

theorem compact_cube_mollification (φ : ContDiffBump (0 : CubePoint)) (u : CubePoint→ℝ)
    (i : HasCompactSupport u) :
    HasCompactSupport (realMollification cubeLebesgue (φ.normed cubeLebesgue) u) :=
  i.convolution (lsmul ℝ ℝ) cube_bump_compact

set_option maxHeartbeats 1200000 in
theorem actual_weak_chart_continuous_representative
    {φ : ℕ→ContDiffBump (0 : CubePoint)} {K : ℝ}
    (R : Tendsto (fun n=>(φ n).rOut) atTop (𝓝 0))
    (r : ∀ n,(φ n).rOut≤K*(φ n).rIn)
    (u u₁ u₂ u₃ : CubePoint→ℝ)
    (iu : Integrable u cubeLebesgue) (i₁ : Integrable u₁ cubeLebesgue)
    (i₂ : Integrable u₂ cubeLebesgue) (i₃ : Integrable u₃ cubeLebesgue)
    (Su : HasCompactSupport u)
    (D₁ : TestedWeakDerivative cubeLebesgue ⊤ cubeDirectionX u u₁)
    (D₂ : TestedWeakDerivative cubeLebesgue ⊤ cubeDirectionY u₁ u₂)
    (D₃ : TestedWeakDerivative cubeLebesgue ⊤ cubeDirectionZ u₂ u₃) :
    ∃ q : CubePoint→ℝ,Continuous q ∧ q=ᵐ[cubeLebesgue] u ∧
      TendstoUniformly (fun n=>realMollification cubeLebesgue ((φ n).normed cubeLebesgue) u) q atTop := by
  let F := fun v n=>realMollification cubeLebesgue ((φ n).normed cubeLebesgue) v
  have S {v : CubePoint→ℝ} (iv : Integrable v cubeLebesgue) (n : ℕ) : ContDiff ℝ ∞ (F v n) :=
    smooth_cube_mollification (φ n) v iv
  have smooth {v : CubePoint→ℝ} (iv : Integrable v cubeLebesgue) (n : ℕ) : Differentiable ℝ (F v n) :=
    (S iv n).differentiable (by simp)
  have A₁ (n : ℕ) : chartDirectional cubeDirectionX (F u n)=F u₁ n :=
    funext (tested_derivative_mollifies _ iu cube_bump_smooth cube_bump_compact D₁)
  have A₂ (n : ℕ) : chartDirectional cubeDirectionY (F u₁ n)=F u₂ n :=
    funext (tested_derivative_mollifies _ i₁ cube_bump_smooth cube_bump_compact D₂)
  have A₃ (n : ℕ) : chartDirectional cubeDirectionZ (F u₂ n)=F u₃ n :=
    funext (tested_derivative_mollifies _ i₂ cube_bump_smooth cube_bump_compact D₃)
  have M (n m : ℕ) (x : CubePoint) : dist (F u n x) (F u m x)≤
      ∫ y,|F u₃ n y-F u₃ m y| ∂cubeLebesgue := by
    have c : ContDiff ℝ ∞ (F u n-F u m) := (S iu n).sub (S iu m)
    have k : HasCompactSupport (F u n-F u m) :=
      (compact_cube_mollification (φ n) u Su).sub (compact_cube_mollification (φ m) u Su)
    have P := chart_compact_mixed_deriv_L1_sup (F u n-F u m) c k x
    rw [chartDirectional_sub (smooth iu n) (smooth iu m),A₁,A₁,
      chartDirectional_sub (smooth i₁ n) (smooth i₁ m),A₂,A₂,
      chartDirectional_sub (smooth i₂ n) (smooth i₂ m),A₃,A₃] at P
    simpa only [Pi.sub_apply,Real.dist_eq] using P
  let d := fun n=>∫ y,|F u₃ n y-u₃ y| ∂cubeLebesgue
  have dL : Tendsto d atTop (𝓝 0) := normalized_mollification_signed_L1 R r i₃
  have I (n : ℕ) : Integrable (fun y=>|F u₃ n y-u₃ y|) cubeLebesgue :=
    ((normalized_mollification_integrable (φ n) i₃).sub i₃).abs
  have B (n m : ℕ) (x : CubePoint) : dist (F u n x) (F u m x)≤d n+d m := by
    refine (M n m x).trans ?_
    unfold d
    rw [←integral_add (I n) (I m)]
    have J : Integrable (fun y=>|F u₃ n y-F u₃ m y|) cubeLebesgue :=
      ((normalized_mollification_integrable (φ n) i₃).sub
        (normalized_mollification_integrable (φ m) i₃)).abs
    exact integral_mono J ((I n).add (I m)) (fun y=>abs_sub_le (F u₃ n y) (u₃ y) (F u₃ m y) |>.trans
      (by rw [abs_sub_comm (u₃ y) (F u₃ m y)]))
  obtain ⟨q,Q⟩ := uniformReal_complete (F u) (fun ε hε=>by
    have H := dL (gt_mem_nhds (half_pos hε))
    obtain ⟨N,hN⟩ := eventually_atTop.mp H
    exact ⟨N,fun n hn m hm x=>(B n m x).trans_lt (by
      have qn := hN n hn
      have qm := hN m hm
      change d n<ε/2 at qn
      change d m<ε/2 at qm
      linarith)⟩)
  refine ⟨q,Q.continuous (Frequently.of_forall (fun n=>(S iu n).continuous)),?_,Q⟩
  filter_upwards [normalized_mollification_L1_ae R r iu] with x hx
  exact tendsto_nhds_unique (Q.tendsto_at x) hx

#print axioms uniformReal_complete
#print axioms actual_weak_chart_continuous_representative
end
end EMClassification.Tod3.SpinWeak

