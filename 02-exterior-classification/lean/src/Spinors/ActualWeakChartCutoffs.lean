import integration_tod3.SpinActualWeakAllWords
import integration_tod3.SpinActualCubeUniformSobolev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Actual nested chart cutoffs for the weak spinor. The larger
one extends the true local connection coefficients, the smaller
one localizes the original weak spinor; both equal one on the
regions where their unmodified physical fields are read. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory TopologicalSpace SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section

theorem smooth_local_coefficient_cutoff {Ω : Opens CubePoint} {χ A : CubePoint→ℝ}
    (hχ : SmoothLocalTest Ω χ) (hA : ContDiffOn ℝ ∞ A Ω) :
    ContDiff ℝ ∞ (fun x=>χ x*A x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x∈Ω
  · exact hχ.1.contDiffAt.mul ((hA x h).contDiffAt (Ω.isOpen.mem_nhds h))
  · have h0 : x∉tsupport χ := fun hy=>h (hχ.2.2 hy)
    have v : ∀ᶠ y in 𝓝 x,y∉tsupport χ :=
      (isClosed_tsupport χ).isOpen_compl.mem_nhds h0
    have e : (fun x=>χ x*A x)=ᶠ[𝓝 x] (fun _=>0) := v.mono (fun y hy=>by
      change χ y*A y=0
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul])
    exact contDiffAt_const.congr_of_eventuallyEq e

structure ActualSpinChartCutoffs (Ω : Opens CubePoint) (x : CubePoint) where
  V : Opens CubePoint
  W : Opens CubePoint
  VΩ : (V : Set CubePoint)⊆Ω
  WV : (W : Set CubePoint)⊆V
  here : x∈W
  K : Set CubePoint
  compactK : IsCompact K
  KV : K⊆V
  η : CubePoint→ℝ
  ηtest : SmoothLocalTest Ω η
  ηone : ∀ y∈V,η y=1
  χ : CubePoint→ℝ
  χsmooth : ContDiff ℝ ∞ χ
  χsupp : tsupport χ⊆K
  χone : ∀ y∈W,χ y=1

theorem actual_spin_chart_cutoffs (Ω : Opens CubePoint) (x : CubePoint) (hx : x∈Ω) :
    Nonempty (ActualSpinChartCutoffs Ω x) := by
  obtain ⟨r,hr,hU⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  let η : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let χ : ContDiffBump x := ⟨r/16,r/8,by positivity,by linarith⟩
  let V : Opens CubePoint := ⟨Metric.ball x (r/4),Metric.isOpen_ball⟩
  let W : Opens CubePoint := ⟨Metric.ball x (r/16),Metric.isOpen_ball⟩
  let K := Metric.closedBall x (r/8)
  refine ⟨⟨V,W,(Metric.ball_subset_ball (by linarith)).trans hU,Metric.ball_subset_ball (by linarith),
    Metric.mem_ball_self (by positivity),K,isCompact_closedBall _ _,
    Metric.closedBall_subset_ball (by linarith),η,⟨η.contDiff,η.hasCompactSupport,?_⟩,
    (fun y hy=>η.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)),
    χ,χ.contDiff,?_,(fun y hy=>χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy))⟩⟩
  · rw [η.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [η]; linarith)).trans hU
  · rw [χ.tsupport_eq]

theorem weak_derivative_restrict_rhs
    {μ : Measure CubePoint} {Ω V : Opens CubePoint} {v : CubePoint} {u g G : CubePoint→ℝ}
    (VΩ : (V : Set CubePoint)⊆Ω) (hh : TestedWeakDerivative μ Ω v u g)
    (read : EqOn G g V) :
    TestedWeakDerivative μ V v u G := by
  intro p hp
  have e (x : CubePoint) : p x*G x=p x*g x := by
    by_cases h : x∈V
    · rw [read h]
    · have z : p x=0 := image_eq_zero_of_notMem_tsupport (fun hy=>h (hp.2.2 hy))
      rw [z,zero_mul,zero_mul]
  simp_rw [e]
  exact hh p ⟨hp.1,hp.2.1,hp.2.2.trans VΩ⟩

theorem local_connection_row_integrable
    {μ : Measure CubePoint} {Ω : Opens CubePoint} {ι : Type*} [Fintype ι]
    (A u : ι→CubePoint→ℝ)
    (hA : ∀ j,ContinuousOn (A j) Ω) (hu : ∀ j,LocallyIntegrableOn (u j) Ω μ) :
    LocallyIntegrableOn (fun x=>∑ j,A j x*u j x) Ω μ := by
  classical
  have I (T : Finset ι) : LocallyIntegrableOn (fun x=>∑ j∈T,A j x*u j x) Ω μ := by
    induction T using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact locallyIntegrableOn_zero
    | @insert i T hi IH =>
        have e : (fun x=>∑ j∈insert i T,A j x*u j x) =
            (fun x=>A i x*u i x)+(fun x=>∑ j∈T,A j x*u j x) := by
          funext x
          change (∑ j∈insert i T,A j x*u j x)=A i x*u i x+∑ j∈T,A j x*u j x
          rw [Finset.sum_insert hi]
        rw [e]
        exact ((hu i).continuousOn_mul (hA i) Ω.isOpen.isLocallyClosed).add IH
  exact I Finset.univ

#print axioms actual_spin_chart_cutoffs
#print axioms smooth_local_coefficient_cutoff
#print axioms weak_derivative_restrict_rhs
#print axioms local_connection_row_integrable
end
end EMClassification.Tod3.SpinWeak

