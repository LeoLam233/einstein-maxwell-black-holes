import integration_tod3.SpinActualMarkedVanishingCutoff
import integration_tod3.SpinActualMarkedCanonicalSourceBridge

/-! Germs and regularizer jets of the actual C30R test χ_T² ξ.
The local annihilator proof can use these exact same tests and
the very same cylindrical weight that pays the global budget. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Tod4 SpinClifford
open scoped Topology ContDiff BigOperators NNReal Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_marked_cutoff_eventually_constant_germ
    (D : ActualSpinEndHeightCover M I) (p : M) (x : SpaceModel) (hx : x∈(A.chart p).target) :
    ∀ᶠ n in atTop,(D.markedCutoff n ∘ (A.chart p).symm)=ᶠ[𝓝 x](fun _=>1) := by
  let h := D.height ∘ (A.chart p).symm
  have C : ContinuousAt h x := D.height_smooth.continuous.continuousAt.comp
    ((A.chart p).symm.continuousOn.continuousAt ((A.chart p).open_target.mem_nhds hx))
  have near : ∀ᶠ y in 𝓝 x,h y<h x+1 :=
    C.eventually (Iio_mem_nhds (lt_add_of_pos_right (h x) zero_lt_one))
  filter_upwards [actual_c30r_spin_cutoffScale_escapes.eventually_ge_atTop (h x+1)] with n R
  have T₀ : 0<actualC30RSpinCutoffScale n := by unfold actualC30RSpinCutoffScale; positivity
  filter_upwards [near] with y q
  exact (actual_spin_smooth_tail_cutoff_reads (actualC30RSpinCutoffScale n) (h y) T₀).2.2.1
    (q.le.trans R)

theorem ActualSpinEndHeightCover.actual_marked_spin_cutoff_eventually_same_chart_germ
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (ξ : ∀ x,F.PhysicalFiber x) (p : M) (x : SpaceModel) (hx : x∈(A.chart p).target) :
    ∀ᶠ n in atTop,F.writtenSection (F.actualSquaredCutoffTest (D.markedCutoff n) ξ) p
      =ᶠ[𝓝 x]F.writtenSection ξ p := by
  filter_upwards [D.actual_marked_cutoff_eventually_constant_germ p x hx] with n g
  filter_upwards [g,(A.chart p).open_target.eventually_mem hx] with y e yt
  have H := F.writtenSection_realMul_in_target (fun z=>D.markedCutoff n z^2) ξ p yt
  unfold ActualC30RMarkedSpinLift.actualSquaredCutoffTest
  rw [H]
  change D.markedCutoff n ((A.chart p).symm y)^2 • F.writtenSection ξ p y=_
  change D.markedCutoff n ((A.chart p).symm y)=1 at e
  rw [e,one_pow,one_smul]

theorem ActualSpinEndHeightCover.actual_same_marked_regularizer_written_value_and_gradient_vanish
    (D : ActualSpinEndHeightCover M I) (p : M) (x : SpaceModel)
    (wS : ContDiffOn ℝ ∞ (fun y=>(D.markedWeight ((A.chart p).symm y):ℝ)) (A.chart p).target)
    (hx : x∈(A.chart p).target) :
    Tendsto (fun n=>D.markedRegularizer n ((A.chart p).symm x)) atTop (𝓝 0) ∧
      ∀ i,Tendsto (fun n=>actualNativeFrameD (A.metric p) (D.markedRegularizer n ∘ (A.chart p).symm) x i)
        atTop (𝓝 0) := by
  refine ⟨D.actual_markedRegularizer_tends_to_zero _,?_⟩
  intro i
  let q := fun y=>(D.markedWeight ((A.chart p).symm y):ℝ)
  let a := fun n=>(actualC30RSpinCutoffScale n)⁻¹
  have dq : DifferentiableAt ℝ q x :=
    (((wS x hx).contDiffAt ((A.chart p).open_target.mem_nhds hx))).differentiableAt (by simp)
  have b (n : ℕ) :
      actualNativeFrameD (A.metric p) (D.markedRegularizer n ∘ (A.chart p).symm) x i=
        a n*actualNativeFrameD (A.metric p) q x i := by
    let h := A.metric p
    have F : fderiv ℝ (D.markedRegularizer n ∘ (A.chart p).symm) x=
        a n • fderiv ℝ q x := (dq.hasFDerivAt.const_mul (a n)).fderiv
    unfold actualNativeFrameD actualNativeFrameCovector normCutSpatialPartial
    rw [F]
    have P : (fun j : Ix3=>(a n • fderiv ℝ q x) (endUnitAxis j))=
        a n • (fun j : Ix3=>fderiv ℝ q x (endUnitAxis j)) := by funext j; rfl
    rw [P,Matrix.mulVec_smul]
    rfl
  have L : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp actual_c30r_spin_cutoffScale_escapes
  simpa only [b,zero_mul] using L.mul_const (actualNativeFrameD (A.metric p) q x i)

#print axioms ActualSpinEndHeightCover.actual_marked_cutoff_eventually_constant_germ
#print axioms ActualSpinEndHeightCover.actual_marked_spin_cutoff_eventually_same_chart_germ
#print axioms ActualSpinEndHeightCover.actual_same_marked_regularizer_written_value_and_gradient_vanish
end
end EMClassification.Tod3.SpinEnd