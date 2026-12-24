import integration_tod3.SpinActualWeakChartCutoffs
import integration_tod3.SpinActualWeakSmooth
import Mathlib.MeasureTheory.Measure.OpenPos

/-! In any genuine product chart, a locally integrable real spinor
satisfying the weak smooth first-order connection equations has a
smooth representative near the given point and satisfies the same
parallel equations pointwise. The proof removes both cutoff
derivatives on the inner open region and uses the original measure
to upgrade the final almost-everywhere identity by continuity. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory TopologicalSpace SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1750000 in
theorem actual_local_weak_parallel_is_smooth
    {ι : Type*} [Fintype ι] (Ω : Opens CubePoint) (x : CubePoint) (hx : x∈Ω)
    (u : ι→CubePoint→ℝ) (A : Fin 3→ι→ι→CubePoint→ℝ)
    (hU : ∀ i,LocallyIntegrableOn (u i) Ω cubeLebesgue)
    (hA : ∀ k i j,ContDiffOn ℝ ∞ (A k i j) Ω)
    (D : ∀ k i,TestedWeakDerivative cubeLebesgue Ω (cubeCoordinate k) (u i)
      (fun y=>∑ j,A k i j y*u j y)) :
    ∃ W : Opens CubePoint,x∈W ∧ (W : Set CubePoint)⊆Ω ∧
      ∃ q : ι→CubePoint→ℝ, (∀ i,ContDiff ℝ ∞ (q i)) ∧
      (∀ i,q i=ᵐ[cubeLebesgue.restrict W] u i) ∧
      (∀ k i y,y∈W→chartDirectional (cubeCoordinate k) (q i) y=∑ j,A k i j y*q j y) := by
  classical
  obtain ⟨P⟩ := actual_spin_chart_cutoffs Ω x hx
  let a := fun k i j y=>P.η y*A k i j y
  have ac (k i j) : ContDiff ℝ ∞ (a k i j) :=
    smooth_local_coefficient_cutoff P.ηtest (hA k i j)
  have ar (k i j) {y : CubePoint} (hy : y∈P.V) : a k i j y=A k i j y := by
    change P.η y*A k i j y=_
    rw [P.ηone y hy,one_mul]
  have UI (i : ι) : LocallyIntegrableOn (u i) P.V cubeLebesgue := (hU i).mono_set P.VΩ
  have RI (k i) : LocallyIntegrableOn (fun y=>∑ j,a k i j y*u j y) P.V cubeLebesgue :=
    local_connection_row_integrable (a k i) u (fun j=>(ac k i j).continuous.continuousOn) UI
  have d (k i) : TestedWeakDerivative cubeLebesgue P.V (cubeCoordinate k) (u i)
      (fun y=>∑ j,a k i j y*u j y) := by
    refine weak_derivative_restrict_rhs P.VΩ (D k i) (fun y hy=>?_ )
    exact Finset.sum_congr rfl (fun j _=>congrArg (·*u j y) (ar k i j hy))
  let p := fun (i j : ι)=>if j=i then P.χ else 0
  have pc (i j) : ContDiff ℝ ∞ (p i j) ∧ tsupport (p i j)⊆P.K := by
    by_cases h : j=i
    · simpa only [p,h,ite_true] using And.intro P.χsmooth P.χsupp
    · simp only [p,h,ite_false,tsupport_zero,empty_subset, and_true]
      exact contDiff_const
  let U := fun i w=>frameSpinRead u (connectionWordCoefficients cubeCoordinate a (p i) w)
  have existsSmooth (i : ι) :
      ∃ s : List (Fin 3)→CubePoint→ℝ,(∀ w,ContDiff ℝ ∞ (s w)) ∧
        (∀ w,s w=ᵐ[cubeLebesgue] U i w) ∧ ∀ k w,chartDirectional (cubeCoordinate k) (s w)=s (k::w) := by
    have H := actual_connection_all_word_derivatives P.compactK P.KV cubeCoordinate a u (p i) UI RI ac
      (pc i) d
    exact actual_weak_chart_smooth_representatives (U i) H.1 H.2
  choose Q Qsmooth Qae Qder using existsSmooth
  let q := fun i=>Q i []
  have O (i : ι) (y : CubePoint) (hy : y∈P.W) : U i [] y=u i y := by
    change (∑ j,p i j y*u j y)=u i y
    rw [Finset.sum_eq_single i]
    · simp [p,P.χone y hy]
    · intro j _ hj
      simp [p,hj]
    · simp
  have qA (i : ι) : q i=ᵐ[cubeLebesgue.restrict P.W] u i := by
    filter_upwards [ae_restrict_of_ae (Qae i []),ae_restrict_mem P.W.isOpen.measurableSet] with y Y hy
    exact Y.trans (O i y hy)
  have first (k : Fin 3) (i : ι) (y : CubePoint) (hy : y∈P.W) :
      U i [k] y=∑ j,A k i j y*u j y := by
    have nb : ∀ᶠ z in 𝓝 y,z∈P.W := P.W.isOpen.mem_nhds hy
    have germ : P.χ=ᶠ[𝓝 y] (fun _=>1) := nb.mono (fun z hz=>P.χone z hz)
    have cz (j : ι) : chartDirectional (cubeCoordinate k) (p i j) y=0 := by
      by_cases h : j=i
      · have E : p i j=P.χ := by simp only [p,h,ite_true]
        rw [E,chartDirectional,germ.fderiv_eq,(hasFDerivAt_const (1:ℝ) y).fderiv]
        rfl
      · have E : p i j=0 := by simp only [p,h,ite_false]
        rw [E,chartDirectional]
        change fderiv ℝ (fun _ : CubePoint=>(0:ℝ)) y (cubeCoordinate k)=0
        rw [(hasFDerivAt_const (0:ℝ) y).fderiv]
        rfl
    have R (j : ι) : (∑ l,p i l y*a k l j y)=A k i j y := by
      rw [Finset.sum_eq_single i]
      · simp [p,P.χone y hy,ar k i j (P.WV hy)]
      · intro l _ hl
        simp [p,hl]
      · simp
    change (∑ j,(chartDirectional (cubeCoordinate k) (p i j) y+∑ l,p i l y*a k l j y)*u j y)=_
    exact Finset.sum_congr rfl (fun j _=>by rw [cz,R,zero_add])
  have Cq (k i) : ContinuousOn (fun y=>∑ j,A k i j y*q j y) P.W := by
    have B (S : Finset ι) : ContinuousOn (fun y=>∑ j∈S,A k i j y*q j y) P.W := by
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuousOn_const
      | @insert j S hj IH =>
        simp only [Finset.sum_insert hj]
        exact ((hA k i j).continuousOn.mono (P.WV.trans P.VΩ)).mul
          ((Qsmooth j []).continuous.continuousOn) |>.add IH
    exact B Finset.univ
  refine ⟨P.W,P.here,P.WV.trans P.VΩ,q,fun i=>Qsmooth i [],qA,?_⟩
  intro k i
  have qJ : ∀ᵐ y ∂cubeLebesgue.restrict P.W,∀ j,q j y=u j y := ae_all_iff.mpr qA
  have ev : chartDirectional (cubeCoordinate k) (q i)=ᵐ[cubeLebesgue.restrict P.W]
      (fun y=>∑ j,A k i j y*q j y) := by
    filter_upwards [ae_restrict_of_ae (Qae i [k]),qJ,ae_restrict_mem P.W.isOpen.measurableSet] with y iy J hy
    change chartDirectional (cubeCoordinate k) (Q i []) y=_
    rw [congrFun (Qder i k []) y,iy,first k i y hy]
    exact Finset.sum_congr rfl (fun j _=>congrArg (fun v : ℝ=>A k i j y*v) (J j).symm)
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq ev P.W.isOpen
    ((smooth_chartDirectional (Qsmooth i []) _).continuous.continuousOn) (Cq k i)

#print axioms actual_local_weak_parallel_is_smooth
end
end EMClassification.Tod3.SpinWeak

