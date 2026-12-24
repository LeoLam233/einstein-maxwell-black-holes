import integration_tod3.SpinActualNativeFormalSymmetry
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The same smooth representative of the physical weighted
Dirac annihilator solves the same actual Dirac equation pointwise.
The true test is a nonnegative bump times its produced Dirac field. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_sqSpin_nonneg (z : Spin) : 0≤sqSpin z := by
  unfold sqSpin hRe
  nlinarith only [sq_nonneg (z 0).re,sq_nonneg (z 0).im,sq_nonneg (z 1).re,sq_nonneg (z 1).im]

theorem actual_sqSpin_zero_forces_zero {z : Spin} (S : sqSpin z=0) : z=0 := by
  unfold sqSpin hRe at S
  have a : (z 0).re=0 := by nlinarith only [S,sq_nonneg (z 0).im,sq_nonneg (z 1).re,sq_nonneg (z 1).im]
  have b : (z 0).im=0 := by nlinarith only [S,sq_nonneg (z 0).re,sq_nonneg (z 1).re,sq_nonneg (z 1).im]
  have c : (z 1).re=0 := by nlinarith only [S,sq_nonneg (z 0).re,sq_nonneg (z 0).im,sq_nonneg (z 1).im]
  have d : (z 1).im=0 := by nlinarith only [S,sq_nonneg (z 0).re,sq_nonneg (z 0).im,sq_nonneg (z 1).re]
  funext k
  fin_cases k
  · exact Complex.ext a b
  · exact Complex.ext c d

theorem actual_native_smooth_weighted_annihilator_is_Dirac_null
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (sym : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (hz : ∀ a,ContDiffOn ℝ ∞ (fun y=>z y a) Ω)
    (ann : ∀ w,ActualNativeSpinTest Ω w→
      (∫ y,actualHorizontalChartDensity h y*hRe (z y) (actualNativeCovariantDirac h w y))=0)
    (x : SpaceModel) (hx : x∈Ω) : actualNativeCovariantDirac h z x=0 := by
  obtain ⟨r,hr,rb⟩ := Metric.isOpen_iff.mp O x hx
  let η : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let K := Metric.closedBall x (r/2)
  let p := actualNativeCovariantDirac h z
  let w : SpaceModel→Spin := fun y=>(η y:ℂ) • p y
  have KΩ : K⊆Ω := (Metric.closedBall_subset_ball (by linarith)).trans rb
  have Ks : tsupport (η : SpaceModel→ℝ)=K := by rw [η.tsupport_eq]
  have qp (a : Fin 2) : ContDiffOn ℝ ∞ (fun y=>p y a) Ω :=
    actual_native_Dirac_components_smooth Ω O h H sym pos z hz a
  have wT : ActualNativeSpinTest Ω w := by
    intro a
    have S : ContDiffOn ℝ ∞ (fun y=>w y a) Ω :=
      (Complex.ofRealCLM.contDiff.comp η.contDiff).contDiffOn.mul (qp a)
    have E : tsupport (fun y=>w y a)⊆K := by
      rw [←Ks]
      exact tsupport_mul_subset_left.trans (by
        apply closure_mono
        intro y hy
        by_contra hz
        exact hy (by simp [show η y=0 from notMem_support.mp hz]))
    have Z (y : SpaceModel) (hy : y∉K) : w y a=0 :=
      image_eq_zero_of_notMem_tsupport (f:=fun y=>w y a) (x:=y) (fun k=>hy (E k))
    exact actual_native_smooth_from_compact_support_inside O S (isCompact_closedBall _ _) KΩ Z
  have e := actual_native_Dirac_formal_symmetry Ω O h H sym pos z w hz wT
  rw [ann w wT] at e
  let m := fun y=>actualHorizontalChartDensity h y*hRe (p y) (w y)
  have mn (y : SpaceModel) : 0≤m y := by
    change 0≤actualHorizontalChartDensity h y*hRe (p y) ((η y:ℂ) • p y)
    rw [hRe_real_smul_right]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg η.nonneg (actual_sqSpin_nonneg _))
  have mI : Integrable m :=
    actual_native_compact_weighted_pair_integrable Ω O h H sym pos p w qp wT
  have mZ : m =ᵐ[(volume : Measure SpaceModel).restrict Ω] 0 :=
    ae_restrict_of_ae ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ mn) mI).mp e)
  have hpD (y : SpaceModel) (hy : y∈Ω) : 0<(h y).det := by
    obtain ⟨S,T⟩ := actual_spin_coframe_gram_positive (h y) (sym y hy) (pos y hy)
    rw [←S,Matrix.det_mul,Matrix.det_transpose]
    exact mul_pos T T
  have dens := (actualMatrix_det_contDiffOn Ω h H).sqrt (fun y hy=>(hpD y hy).ne')
  have mc : ContinuousOn m Ω :=
    (dens.mul (actual_native_hRe_components_smooth Ω p w qp (fun a=>(wT a).1.contDiffOn))).continuousOn
  have M : EqOn m 0 Ω := MeasureTheory.Measure.eqOn_open_of_ae_eq mZ O mc continuous_const.continuousOn
  have ηx : η x=1 := η.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [η]; positivity))
  have hxZ := M hx
  change actualHorizontalChartDensity h x*hRe (p x) ((η x:ℂ) • p x)=0 at hxZ
  rw [hRe_real_smul_right,ηx,one_mul] at hxZ
  have denp : 0<actualHorizontalChartDensity h x := Real.sqrt_pos.2 (hpD x hx)
  exact actual_sqSpin_zero_forces_zero ((mul_eq_zero.mp hxZ).resolve_left denp.ne')

#print axioms actual_sqSpin_zero_forces_zero
#print axioms actual_native_smooth_weighted_annihilator_is_Dirac_null
end
end EMClassification.Tod3.SpinClifford
