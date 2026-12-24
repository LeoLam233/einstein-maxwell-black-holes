import integration_tod3.RestActualScalarCovariantHessianPull
import TOD4_HODGE_MATRIX_NATURALITY_R2

/-! Four scalar harmonic functions, composed with their actual
smooth inverse chart, give the four exact inverse-density
conditions in the physical shifted chart. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 ChartCovariance StationaryRicci
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_pull_metric_inverse_contraction
    (g G J : Mat) (hG : G=J.transpose*g*J) (hg : IsUnit g.det) (hu : IsUnit G.det)
    (hj : IsUnit J.det) :
    J*G⁻¹*J.transpose=g⁻¹ := by
  have l : J*J⁻¹=1 := Matrix.mul_nonsing_inv _ hj
  have t : (J⁻¹).transpose*J.transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose l
  have inv : G*G⁻¹=1 := Matrix.mul_nonsing_inv _ hu
  have p : g*J=(J⁻¹).transpose*G := by
    rw [hG]
    calc
      _=((J⁻¹).transpose*J.transpose)*g*J := by rw [t,one_mul]
      _=_ := by noncomm_ring
  have C : g*(J*G⁻¹*J.transpose)=1 := by
    calc
      _=(g*J)*G⁻¹*J.transpose := by noncomm_ring
      _=((J⁻¹).transpose*(G*G⁻¹))*J.transpose := by rw [p]; noncomm_ring
      _=_ := by rw [inv,mul_one,t]
  simpa only [←mul_assoc,Matrix.nonsing_inv_mul g hg,one_mul,mul_one] using
    congrArg (fun A : Mat=>g⁻¹*A) C

theorem rest_actual_coordinate_pull_written_smooth
    (g : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (V Ω : Set SpaceTimeModel)
    (O : IsOpen V) (F : ContDiffOn ℝ ∞ f V) (map : MapsTo f V Ω)
    (G : ∀ a b,ContDiffOn ℝ ∞ (fun y=>g y a b) Ω) (a b : Ix4) :
    ContDiffOn ℝ ∞ (fun x=>actualCoordinatePull f g x a b) V := by
  have j := actual_chartJacobian_smoothOn f V O F
  unfold actualCoordinatePull
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact ContDiffOn.sum (fun k _=>ContDiffOn.mul
    (ContDiffOn.sum (fun l _=>(j l a).mul ((G l k).comp F map))) (j k b))

theorem rest_actual_written_densitized_wave_is_scalar
    (g : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (u : SpaceTimeModel→ℝ)
    (V Ω : Set SpaceTimeModel) (V0 : IsOpen V) (Ω0 : IsOpen Ω)
    (fS : ContDiffOn ℝ ∞ f V) (fmap : MapsTo f V Ω)
    (gS : ∀ a b,ContDiffOn ℝ ∞ (fun y=>g y a b) Ω)
    (uS : ContDiffOn ℝ ∞ u Ω)
    (sym : ∀ y,(g y).transpose=g y) (neg : ∀ y∈Ω,(g y).det<0)
    (hJ : ∀ x∈V,IsUnit (actualChartJacobian f x).det)
    (x : SpaceTimeModel) (hx : x∈V) :
    normOriginalActualWrittenWave (actualCoordinatePull f g) (u ∘ f) x=
      normOriginalActualWrittenWave g u (f x) := by
  let G := actualCoordinatePull f g
  let X := f x
  let J := actualChartJacobian f x
  have xΩ : X∈Ω := fmap hx
  have nj (y : SpaceTimeModel) (hy : y∈V) : (G y).det<0 :=
    actual_coordinatePull_negative_det g f y (neg _ (fmap hy)) (hJ y hy)
  have newU : ContDiffAt ℝ ∞ (u ∘ f) x := ((uS.comp fS fmap) x hx).contDiffAt (V0.mem_nhds hx)
  have oldU : ContDiffAt ℝ ∞ u X := (uS X xΩ).contDiffAt (Ω0.mem_nhds xΩ)
  have oldD : ∀ a b,DifferentiableAt ℝ (fun y=>g y a b) X :=
    fun a b=>((gS a b X xΩ).contDiffAt (Ω0.mem_nhds xΩ)).differentiableAt (by simp)
  have gU : IsUnit (g X).det := isUnit_iff_ne_zero.mpr (neg X xΩ).ne
  have GU : IsUnit (G x).det := isUnit_iff_ne_zero.mpr (nj x hx).ne
  have gconn := actual_genericChartMetricConnectionAt g Ω Ω0 gS
    (fun y a b=>congrArg (fun M : Mat=>M b a) (sym y)) (fun y hy=>(neg y hy).ne) X xΩ
  rw [rest_actual_written_density_times_covariant_hessian G _ x V V0 hx
    (rest_actual_coordinate_pull_written_smooth g f V Ω V0 fS fmap gS)
    (actual_coordinatePull_symmetric g f sym) nj newU,
    rest_actual_written_density_times_covariant_hessian g u X Ω Ω0 xΩ gS sym neg oldU]
  let H := Matrix.of (restWrittenScalarCovariantHessian g u X)
  let K := Matrix.of (restWrittenScalarCovariantHessian G (u ∘ f) x)
  have pull : K=J.transpose*H*J := by
    ext i j
    have E := rest_actual_written_covariant_scalar_hessian_pull g f u x
      (((fS x hx).contDiffAt (V0.mem_nhds hx)).of_le (by simp)) (oldU.of_le (by simp))
      (hJ x hx) gconn gU oldD i j
    change K i j=∑ a : Ix4,∑ b : Ix4,J a i*J b j*H a b at E
    rw [E]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>by ring))
  have q := rest_actual_pull_metric_inverse_contraction (g X) (G x) J rfl gU GU (hJ x hx)
  have w : matrixFrobeniusRead (G x)⁻¹ K=matrixFrobeniusRead (g X)⁻¹ H := by
    rw [pull,matrixFrobenius_read_pull,q]
  change (∑ i : Ix4,∑ j : Ix4,(G x)⁻¹ i j*K i j)=∑ i : Ix4,∑ j : Ix4,(g X)⁻¹ i j*H i j
  simpa only [matrixFrobeniusRead,LinearMap.coe_mk,AddHom.coe_mk,mul_comm] using w

theorem rest_actual_written_wave_reads_coordinate_density_column
    (g : Cov2) (x : SpaceTimeModel) (j : Ix4) :
    normOriginalActualWrittenWave g (axisRead j) x=
      (chartVolumeDensity g x)⁻¹*
        (∑ i : Ix4,chartPartial (fun y=>originalHarmonicDensityInverse g y i j) x i) := by
  have E (i : Ix4) : (fun y=>∑ k : Ix4,originalHarmonicDensityInverse g y i k*chartPartial (axisRead j) y k)=
      (fun y=>originalHarmonicDensityInverse g y i j) := by
    funext y
    have χ (k : Ix4) : chartPartial (axisRead j) y k=if k=j then 1 else 0 := by
      unfold chartPartial
      rw [(axisRead j).hasFDerivAt.fderiv]
      by_cases hk : k=j
      · subst k; simp [axisRead,eAxis]
      · simp [axisRead,eAxis,hk,Ne.symm hk]
    simp only [χ,mul_ite,mul_one,mul_zero]
    simp
  unfold normOriginalActualWrittenWave
  simp_rw [E]

theorem rest_actual_written_wave_eq_on_open_germ
    (g : Cov2) (u v : SpaceTimeModel→ℝ) (U : Set SpaceTimeModel) (O : IsOpen U)
    (E : EqOn u v U) (x : SpaceTimeModel) (hx : x∈U) :
    normOriginalActualWrittenWave g u x=normOriginalActualWrittenWave g v x := by
  have P (y : SpaceTimeModel) (hy : y∈U) (a : Ix4) : chartPartial u y a=chartPartial v y a := by
    have h : u=ᶠ[𝓝 y]v := (O.eventually_mem hy).mono (fun _ h=>E h)
    unfold chartPartial
    rw [h.fderiv_eq]
  unfold normOriginalActualWrittenWave
  congr 1
  refine Finset.sum_congr rfl (fun i _=>?_ )
  have h : (fun y=>∑ a : Ix4,originalHarmonicDensityInverse g y i a*chartPartial u y a)=ᶠ[𝓝 x]
      (fun y=>∑ a : Ix4,originalHarmonicDensityInverse g y i a*chartPartial v y a) :=
    (O.eventually_mem hx).mono (fun y hy=>by simp only [P y hy])
  change (fderiv ℝ (fun y=>∑ a : Ix4,originalHarmonicDensityInverse g y i a*chartPartial u y a) x) (eAxis i)=
    (fderiv ℝ (fun y=>∑ a : Ix4,originalHarmonicDensityInverse g y i a*chartPartial v y a) x) (eAxis i)
  rw [h.fderiv_eq]

theorem rest_actual_harmonic_density_from_the_four_true_solved_coordinates
    (g : Cov2) (f u : SpaceTimeModel→SpaceTimeModel)
    (V Ω : Set SpaceTimeModel) (V0 : IsOpen V) (Ω0 : IsOpen Ω)
    (fS : ContDiffOn ℝ ∞ f V) (fmap : MapsTo f V Ω)
    (gS : ∀ a b,ContDiffOn ℝ ∞ (fun y=>g y a b) Ω)
    (uS : ContDiffOn ℝ ∞ u Ω) (inverse : ∀ x∈V,u (f x)=x)
    (sym : ∀ y,(g y).transpose=g y) (neg : ∀ y∈Ω,(g y).det<0)
    (hJ : ∀ x∈V,IsUnit (actualChartJacobian f x).det)
    (solved : ∀ y∈Ω,∀ a,normOriginalActualWrittenWave g (fun z=>u z a) y=0)
    (x : SpaceTimeModel) (hx : x∈V) (j : Ix4) :
    (∑ i : Ix4,chartPartial (fun y=>originalHarmonicDensityInverse (actualCoordinatePull f g) y i j) x i)=0 := by
  let G := actualCoordinatePull f g
  have E := rest_actual_written_densitized_wave_is_scalar g f (fun z=>u z j) V Ω V0 Ω0 fS fmap gS
    ((axisRead j).contDiff.comp_contDiffOn uS) sym neg hJ x hx
  rw [solved (f x) (fmap hx) j] at E
  have Q : EqOn ((fun z=>u z j) ∘ f) (axisRead j) V :=
    fun y hy=>congrArg (fun Z : SpaceTimeModel=>Z j) (inverse y hy)
  rw [rest_actual_written_wave_eq_on_open_germ G _ _ V V0 Q x hx,
    rest_actual_written_wave_reads_coordinate_density_column G x j] at E
  have Gneg := actual_coordinatePull_negative_det g f x (neg _ (fmap hx)) (hJ x hx)
  have D0 : chartVolumeDensity G x≠0 := (Real.sqrt_pos.2 (abs_pos.mpr Gneg.ne)).ne'
  exact (mul_eq_zero.mp E).resolve_left (inv_ne_zero D0)

#print axioms rest_actual_pull_metric_inverse_contraction
#print axioms rest_actual_written_densitized_wave_is_scalar
#print axioms rest_actual_harmonic_density_from_the_four_true_solved_coordinates
end
end EMClassification.Tod3.RestHarmonic
