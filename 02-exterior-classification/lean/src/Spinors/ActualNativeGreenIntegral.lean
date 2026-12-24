import integration_tod3.SpinActualNativeGreenDivergence
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! From the actual native pointwise Green divergence to the same
Lebesgue integral pairing. Each derivative integrates to zero
because its actual current has compact support, not from an
asymptotic boundary convention. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_native_compact_directional_integral_zero
    (p : SpaceModel→ℝ) (s : ContDiff ℝ 1 p) (k : HasCompactSupport p) (v : SpaceModel) :
    (∫ x,fderiv ℝ p x v)=0 := by
  let q := fun x=>fderiv ℝ p x v
  have kq : HasCompactSupport q := k.fderiv_apply ℝ v
  have iq : Integrable q :=
    ((s.fderiv_right (m:=0) (by simp)).clm_apply contDiff_const).continuous.integrable_of_hasCompactSupport kq
  have ip : Integrable p := s.continuous.integrable_of_hasCompactSupport k
  have J := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ:=(volume : Measure SpaceModel)) (B:=ContinuousLinearMap.mul ℝ ℝ)
    (f:=fun _ : SpaceModel=>(1:ℝ)) (f':=fun _=>0) (g:=p) (g':=q) (v:=v)
    (by simp) (by simpa using iq) (by simpa using ip)
    (fun x _=>(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).hasLineDerivAt v)
    (fun x _=>(s.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v)
  simpa using J

theorem actual_native_spin_green_integral_of_current
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (sym : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (z w : SpaceModel→Spin) (hz : ∀ x∈Ω,∀ a,DifferentiableAt ℝ (fun y=>z y a) x)
    (hw : ∀ x∈Ω,∀ a,DifferentiableAt ℝ (fun y=>w y a) x)
    (cw : ∀ a,tsupport (fun y=>w y a)⊆Ω)
    (s : ∀ i,ContDiff ℝ 1 (actualNativeSpinGreenCurrent h z w i))
    (k : ∀ i,HasCompactSupport (actualNativeSpinGreenCurrent h z w i)) :
    (∫ x,actualHorizontalChartDensity h x*(hRe (actualNativeCovariantDirac h z x) (w x)-
      hRe (z x) (actualNativeCovariantDirac h w x)))=0 := by
  let J := actualNativeSpinGreenCurrent h z w
  have off (y : SpaceModel) (hy : y∉Ω) (a : Fin 2) : w y a=0 :=
    image_eq_zero_of_notMem_tsupport (f:=fun t : SpaceModel=>w t a) (x:=y) (fun h=>hy (cw a h))
  have offP (y : SpaceModel) (hy : y∉Ω) (i : Ix3) : actualNativeSpinPartial i w y=0 := by
    funext a
    unfold actualNativeSpinPartial
    rw [fderiv_of_notMem_tsupport ℝ (fun h=>hy (cw a h))]
    rfl
  have supp (i : Ix3) : tsupport (J i)⊆tsupport (fun y=>w y 0)∪tsupport (fun y=>w y 1) := by
    have CK : IsClosed (tsupport (fun y=>w y 0)∪tsupport (fun y=>w y 1)) :=
      (isClosed_tsupport (fun y=>w y 0)).union (isClosed_tsupport (fun y=>w y 1))
    apply closure_minimal _ CK
    intro y hy
    by_contra hn
    have W (a : Fin 2) : w y a=0 := by
      fin_cases a
      · exact image_eq_zero_of_notMem_tsupport (f:=fun t : SpaceModel=>w t 0) (x:=y) (fun m=>hn (Or.inl m))
      · exact image_eq_zero_of_notMem_tsupport (f:=fun t : SpaceModel=>w t 1) (x:=y) (fun m=>hn (Or.inr m))
    have e : w y=0 := funext W
    exact hy (by change actualNativeSpinGreenCurrent h z w i y=0; simp [actualNativeSpinGreenCurrent,e,hRe])
  have E (y : SpaceModel) :
      (∑ i,normCutSpatialPartial (J i) y i)=
        actualHorizontalChartDensity h y*(hRe (actualNativeCovariantDirac h z y) (w y)-
          hRe (z y) (actualNativeCovariantDirac h w y)) := by
    by_cases hy : y∈Ω
    · exact actual_native_spin_Green_divergence Ω O h y hy H sym pos z w (hz y hy) (hw y hy)
    · have i0 (i : Ix3) : normCutSpatialPartial (J i) y i=0 := by
        have hnot : y∉tsupport (J i) := fun v=>hy
          ((union_subset (cw 0) (cw 1)) (supp i v))
        rw [normCutSpatialPartial,fderiv_of_notMem_tsupport ℝ hnot]
        rfl
      have e : w y=0 := funext (off y hy)
      have d : actualNativeCovariantDirac h w y=0 := by
        unfold actualNativeCovariantDirac actualCovariantDiracJet
        simp [e,offP y hy,writtenSpinConnection,clV,cl]
      simp [i0,e,d,hRe]
  have I (i : Ix3) : Integrable (fun y=>normCutSpatialPartial (J i) y i) :=
    (((s i).fderiv_right (m:=0) (by simp)).clm_apply contDiff_const).continuous.integrable_of_hasCompactSupport
      ((k i).fderiv_apply ℝ (endUnitAxis i))
  rw [←show (fun y=>∑ i,normCutSpatialPartial (J i) y i)=
    fun y=>actualHorizontalChartDensity h y*(hRe (actualNativeCovariantDirac h z y) (w y)-
      hRe (z y) (actualNativeCovariantDirac h w y)) from funext E]
  rw [integral_finsetSum _ (fun i _=>I i)]
  apply Finset.sum_eq_zero
  intro i _
  exact actual_native_compact_directional_integral_zero (J i) (s i) (k i) (endUnitAxis i)

#print axioms actual_native_compact_directional_integral_zero
#print axioms actual_native_spin_green_integral_of_current
end
end EMClassification.Tod3.SpinClifford
