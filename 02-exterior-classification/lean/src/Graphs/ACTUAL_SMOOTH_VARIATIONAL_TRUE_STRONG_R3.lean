import integration_tod3.SpinActualLocalSmoothVariationalScalar
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The regularized scalar is not merely an a.e. substitute:
its ordinary divergence equals the original smooth forcing on
the same open chart. Green's current is compactly supported
because it uses only the genuine local test. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1600000 in
theorem actualGraph_cube_smooth_scalar_same_divergence
    (W : Opens CubePoint) (A : Fin 3→Fin 3→CubePoint→ℝ)
    (aC : ∀ i j,ContDiffOn ℝ ∞ (A i j) W)
    (sym : ∀ y∈W,∀ i j,A i j y=A j i y)
    (u q f : CubePoint→ℝ) (qC : ContDiffOn ℝ ∞ q W)
    (fC : ContDiffOn ℝ ∞ f W) (same : q=ᵐ[cubeLebesgue.restrict W] u)
    (eq : weakChartDivergenceEquation cubeLebesgue W A u f (fun _ _=>0)) :
    EqOn (chartDivergenceScalar A q) f W := by
  let L := fun y=>chartDivergenceScalar A q y - f y
  let C := fun i j y=>A i j y*chartDirectional (cubeCoordinate j) q y
  have cQ (j : Fin 3) : ContDiffOn ℝ ∞ (chartDirectional (cubeCoordinate j) q) W := by
    exact (qC.fderiv_of_isOpen W.isOpen (m:=∞) (by simp)).clm_apply contDiffOn_const
  have cC (i j : Fin 3) : ContDiffOn ℝ ∞ (C i j) W := (aC i j).mul (cQ j)
  have hL : ContinuousOn L W := by
    have T (i j : Fin 3) : ContinuousOn (chartDirectional (cubeCoordinate i) (C i j)) W := by
      exact ((cC i j).fderiv_of_isOpen W.isOpen (m:=0) (by simp)).continuousOn.clm_apply continuousOn_const
    exact (continuousOn_finsetSum _ (fun i _=>continuousOn_finsetSum _ (fun j _=>T i j))).sub fC.continuousOn
  have hI : LocallyIntegrableOn L W cubeLebesgue := hL.locallyIntegrableOn W.isOpen.measurableSet
  have test (p : CubePoint→ℝ) (hp : SmoothLocalTest W p) :
      (∫ y,p y*L y ∂cubeLebesgue)=0 := by
    let B := fun i j y=>A i j y*chartDirectional (cubeCoordinate j) p y
    let J := fun i j y=>q y*B i j y-p y*C i j y
    have bT (i j : Fin 3) : SmoothLocalTest W (B i j) := by
      have P := hp.directional (cubeCoordinate j)
      have bC : ContDiff ℝ ∞ (B i j) := by
        simpa only [B,mul_comm] using actual_cube_cutoff_extension_smooth_only_local W _ _ P.1 P.2.2 (aC i j)
      have bS : tsupport (B i j)⊆tsupport (chartDirectional (cubeCoordinate j) p) :=
        tsupport_mul_subset_right
      exact ⟨bC,P.2.1.of_isClosed_subset isClosed_closure bS,bS.trans P.2.2⟩
    have jT (i j : Fin 3) : SmoothLocalTest W (J i j) := by
      have b := bT i j
      have Q := actual_cube_cutoff_extension_smooth_only_local W _ q b.1 b.2.2 qC
      have P := actual_cube_cutoff_extension_smooth_only_local W p _ hp.1 hp.2.2 (cC i j)
      have S : tsupport (J i j)⊆tsupport p := by
        refine (tsupport_sub _ _).trans (union_subset ?_ tsupport_mul_subset_left)
        exact tsupport_mul_subset_right.trans (tsupport_mul_subset_right.trans
          (tsupport_fderiv_apply_subset ℝ (cubeCoordinate j)))
      exact ⟨(by simpa only [J,mul_comm] using Q.sub P),hp.2.1.of_isClosed_subset isClosed_closure S,S.trans hp.2.2⟩
    have dj (i j : Fin 3) : Integrable (chartDirectional (cubeCoordinate i) (J i j)) cubeLebesgue :=
      ((jT i j).directional _).1.continuous.integrable_of_hasCompactSupport ((jT i j).directional _).2.1
    have green (y : CubePoint) :
        (∑ i : Fin 3,∑ j : Fin 3,chartDirectional (cubeCoordinate i) (J i j) y)=
          q y*chartDivergenceScalar A p y-p y*chartDivergenceScalar A q y := by
      by_cases hy : y∈W
      · have DP := hp.1.differentiable (by simp) y
        have DQ := (qC.contDiffAt (W.isOpen.mem_nhds hy)).differentiableAt (by simp)
        have E (i j : Fin 3) :
            chartDirectional (cubeCoordinate i) (J i j) y=
            (chartDirectional (cubeCoordinate i) q y*B i j y+
              q y*chartDirectional (cubeCoordinate i) (B i j) y)-
            (chartDirectional (cubeCoordinate i) p y*C i j y+
              p y*chartDirectional (cubeCoordinate i) (C i j) y) := by
          have DB := (bT i j).1.differentiable (by simp) y
          have DC := ((cC i j).contDiffAt (W.isOpen.mem_nhds hy)).differentiableAt (by simp)
          change (fderiv ℝ (q * B i j - p * C i j) y) (cubeCoordinate i)=_
          rw [fderiv_sub (DQ.mul DB) (DP.mul DC),fderiv_mul DQ DB,fderiv_mul DP DC]
          unfold chartDirectional
          simp only [_root_.sub_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
          ring
        have cancel :
            (∑ i : Fin 3,∑ j : Fin 3,chartDirectional (cubeCoordinate i) q y*B i j y)=
            ∑ i : Fin 3,∑ j : Fin 3,chartDirectional (cubeCoordinate i) p y*C i j y := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i _
          dsimp only [B,C]
          rw [sym y hy i j]
          ring
        simp only [E,Finset.sum_add_distrib,Finset.sum_sub_distrib]
        rw [cancel]
        simp only [←Finset.mul_sum]
        dsimp only [B,C,chartDivergenceScalar]
        ring
      · have off (r : CubePoint→ℝ) (s : SmoothLocalTest W r) :
            r y=0 := image_eq_zero_of_notMem_tsupport (fun m=>hy (s.2.2 m))
        have z (i j : Fin 3) : chartDirectional (cubeCoordinate i) (J i j) y=0 :=
          off _ ((jT i j).directional _)
        have bz (i j : Fin 3) : chartDirectional (cubeCoordinate i) (B i j) y=0 :=
          off _ ((bT i j).directional _)
        simp only [z,Finset.sum_const_zero,off p hp,zero_mul,sub_zero,chartDivergenceScalar]
        change 0=q y*(∑ i : Fin 3,∑ j : Fin 3,chartDirectional (cubeCoordinate i) (B i j) y)
        simp only [bz,Finset.sum_const_zero,mul_zero]
    have ibp : (∫ y,(q y*chartDivergenceScalar A p y-p y*chartDivergenceScalar A q y) ∂cubeLebesgue)=0 := by
      rw [←show (fun y=>∑ i : Fin 3,∑ j : Fin 3,chartDirectional (cubeCoordinate i) (J i j) y)=
        (fun y=>q y*chartDivergenceScalar A p y-p y*chartDivergenceScalar A q y) from funext green]
      rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>dj i j))]
      apply Finset.sum_eq_zero
      intro i _
      rw [integral_finsetSum _ (fun j _=>dj i j)]
      exact Finset.sum_eq_zero (fun j _=>actual_cube_compact_directional_integral_zero (J i j)
        ((jT i j).1.of_le (by simp)) (jT i j).2.1 _)
    have offD (y : CubePoint) (hy : y∉W) : chartDivergenceScalar A p y=0 := by
      unfold chartDivergenceScalar
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      exact image_eq_zero_of_notMem_tsupport (fun m=>hy (((bT i j).directional _).2.2 m))
    have eqW := (ae_restrict_iff' W.isOpen.measurableSet).mp same
    have E : (∫ y,chartDivergenceScalar A p y*q y ∂cubeLebesgue)=
        ∫ y,chartDivergenceScalar A p y*u y ∂cubeLebesgue := by
      apply integral_congr_ae
      filter_upwards [eqW] with y Y
      by_cases z : y∈W
      · rw [Y z]
      · rw [offD y z,zero_mul,zero_mul]
    have H := eq p hp
    simp only [firstOrderTestLoad,mul_zero,Finset.sum_const_zero,add_zero] at H
    have iq : Integrable (fun y=>chartDivergenceScalar A p y*q y) cubeLebesgue := by
      have Q := qC.continuousOn.locallyIntegrableOn (μ:=cubeLebesgue) W.isOpen.measurableSet
      simp only [chartDivergenceScalar,Finset.sum_mul]
      exact integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>((bT i j).directional _).integrable_mul Q))
    have ih : Integrable (fun y=>p y*chartDivergenceScalar A q y) cubeLebesgue := by
      have H' : ContinuousOn (chartDivergenceScalar A q) W := by
        have Z := hL.add fC.continuousOn
        apply Z.congr
        intro y _
        dsimp only [L,Pi.add_apply]
        ring
      exact hp.integrable_mul (H'.locallyIntegrableOn W.isOpen.measurableSet)
    have if' := hp.integrable_mul (fC.continuousOn.locallyIntegrableOn (μ:=cubeLebesgue) W.isOpen.measurableSet)
    have ibp' : (∫ y,q y*chartDivergenceScalar A p y ∂cubeLebesgue)-
        (∫ y,p y*chartDivergenceScalar A q y ∂cubeLebesgue)=0 := by
      rwa [integral_sub (by simpa only [mul_comm] using iq) ih] at ibp
    change (∫ y,p y*(chartDivergenceScalar A q y-f y) ∂cubeLebesgue)=0
    simp_rw [mul_sub]
    rw [integral_sub ih if',←H,←E]
    simpa only [mul_comm] using sub_eq_zero.mpr (sub_eq_zero.mp ibp').symm
  have P : ∀ᵐ y ∂cubeLebesgue,y∈W→L y=0 :=
    W.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hI (fun p pC pK pW=>by
      simpa only [smul_eq_mul] using test p ⟨pC,pK,pW⟩)
  have E : L=ᵐ[cubeLebesgue.restrict W] (fun _=>0) :=
    (ae_restrict_iff' W.isOpen.measurableSet).mpr P
  intro y hy
  exact sub_eq_zero.mp (MeasureTheory.Measure.eqOn_open_of_ae_eq E W.isOpen hL continuousOn_const hy)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_cube_smooth_scalar_same_divergence
