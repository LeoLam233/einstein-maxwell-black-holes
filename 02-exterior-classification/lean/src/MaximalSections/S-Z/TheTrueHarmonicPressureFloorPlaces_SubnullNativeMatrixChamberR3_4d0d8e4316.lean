import C30RTod5PhysicalNearFlatInverseSlotsPayTheUniformTrueStationaryPressureAndSlopeChamberWithoutAnyChosenHeightR2
import integration_tod3.RestActualMetricSmoothUniform
import integration_tod3.RestActualSpatialInverseEllipticity

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ

/-- The physical ADM flat matrix fixes one compact genuine
four dimensional negative-determinant neighborhood in which
all sixteen slots of the actual inverse are close to their
exact Minkowski values. -/
theorem c30rTod5_the_native_inverse_near_the_actual_flat_ADM_matrix_has_its_uniform_true_slot_aperture
    (δ:ℝ)(δp:0<δ):
    ∃ρ>0,∀ B:Mat,‖B-originalRestFlatMetric‖≤ρ→
      B.det< -(1/4:ℝ) ∧
      |(B⁻¹) 0 0+1|≤δ ∧
      (∀i:Ix3,|(B⁻¹) 0 i.succ|≤δ) ∧
      ∀i j:Ix3,|(B⁻¹) i.succ j.succ-(if i=j then 1 else 0)|≤δ:=by
  let F:=originalRestFlatMetric
  have U:F∈restTimelikeCoefficientDomain:=by
    change originalRestFlatMetric∈restTimelikeCoefficientDomain
    rw [←rest_actual_eta_equals_original_flat]
    exact rest_actual_eta_is_timelike
  have D:ContDiffOn ℝ ∞ (fun B:Mat=>B⁻¹) restTimelikeCoefficientDomain:=by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    exact restTimelike_inverse_entry_smooth i
  have C:ContinuousAt (fun B:Mat=>‖B⁻¹-F‖) F:=
    ((D.contDiffAt (restTimelikeCoefficientDomain_open.mem_nhds U)).continuousAt.sub continuousAt_const).norm
  have z:‖F⁻¹-F‖=0:=by rw [rest_actual_flat_inverse_is_flat,sub_self,norm_zero]
  have p:∀ᶠ B in 𝓝 F,‖B⁻¹-F‖<δ:=C.eventually (Iio_mem_nhds (by simpa only [z] using δp))
  have det:F.det=(-1:ℝ):=by
    unfold F
    rw [←rest_actual_eta_equals_original_flat,ηLorentzFour_det]
  have N:∀ᶠ B:Mat in 𝓝 F,B.det< -(1/4:ℝ):=
    restMetric_det_contDiff.continuous.continuousAt.eventually (Iio_mem_nhds (show F.det < -(1/4:ℝ) by rw [det]; norm_num))
  have ev:{B:Mat|B.det< -(1/4:ℝ) ∧ ‖B⁻¹-F‖<δ}∈𝓝 F:=N.and p
  obtain ⟨ρ,ρp,R⟩:=Metric.nhds_basis_closedBall.mem_iff.mp ev
  refine ⟨ρ,ρp,fun B b=>?_⟩
  have bd:B∈closedBall F ρ:=by simpa only [mem_closedBall,dist_eq_norm] using b
  have l:=R bd
  have S (i j:Ix4):|(B⁻¹) i j-F i j|≤δ:=
    (Matrix.norm_entry_le_entrywise_sup_norm (B⁻¹-F) (i:=i) (j:=j)).trans l.2.le
  have t:F 0 0=(-1:ℝ):=by norm_num [F,originalRestFlatMetric,Matrix.diagonal_apply]
  have m (i:Ix3):F 0 i.succ=0:=by fin_cases i <;> norm_num [F,originalRestFlatMetric,Matrix.diagonal_apply]
  have sm (i j:Ix3):F i.succ j.succ=(if i=j then 1 else 0):=by
    fin_cases i <;> fin_cases j <;> norm_num [F,originalRestFlatMetric,Matrix.diagonal_apply]
  refine ⟨l.1,?_,fun i=>?_,fun i j=>?_⟩
  · simpa only [t,sub_neg_eq_add] using S 0 0
  · simpa only [m,sub_zero] using S 0 i.succ
  · simpa only [sm] using S i.succ j.succ

/-- The uniform genuine old pressure is stronger than a bounded
slope: near the actual ADM Minkowski coefficients it confines
the same slope to a Euclidean ball strictly inside the null unit
sphere. Its enlarged convex ball has a common pressure floor,
the original spatial inverse coercivity and real volume price. -/
theorem c30rTod5_the_same_old_pressure_and_cartesian_gradient_enter_one_common_convex_measured_metric_slope_chamber
    (J P:ℝ)(J0:0≤J)(P0:0<P):
    ∃ρ>0,∃k l a:ℝ,0<k ∧ k<l ∧ l<1 ∧ 0<a ∧
    ∀ B:Mat,‖B-originalRestFlatMetric‖≤ρ→
      let pr:=fun p:V=>stationaryGraphPressure (fun _:E=>B) (fun _ i=>p i) 0
      B.det< -(1/4:ℝ) ∧
      (∀p:V,‖p‖≤J→P≤pr p→‖p‖≤k) ∧
      (∀p:V,‖p‖≤l→a≤pr p ∧ pr p≤2) ∧
      ∀v:V,(1/2:ℝ)*‖v‖^2≤∑i:Ix3,∑j:Ix3,(B⁻¹) i.succ j.succ*v i*v j:=by
  let b:=min P (1/2)
  have b0:0<b:=lt_min P0 (by norm_num)
  have bB:b≤(1/2:ℝ):=min_le_right _ _
  have bP:b≤P:=min_le_left _ _
  let k:=1-b/8
  let l:=1-b/16
  let a:=b/32
  have k0:0<k:=by dsimp [k];linarith
  have kl:k<l:=by dsimp [k,l];linarith
  have l1:l<1:=by dsimp [l];linarith
  let M:=1+6*J+9*J^2
  have M0:0<M:=by dsimp [M];positivity
  let δ:=min (1/18) (min (b/512) (b/(2*M)))
  have δ0:0<δ:=lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have δS:δ≤(1/18:ℝ):=min_le_left _ _
  have δb:δ≤b/512:=(min_le_right _ _).trans (min_le_left _ _)
  have δM:δ≤b/(2*M):=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ,ρ0,R⟩:=c30rTod5_the_native_inverse_near_the_actual_flat_ADM_matrix_has_its_uniform_true_slot_aperture δ δ0
  refine ⟨ρ,ρ0,k,l,a,k0,kl,l1,by positivity,?_⟩
  intro B Bn pr
  obtain ⟨neg,T,U,V₀⟩:=R B Bn
  have e (p:V):=
    c30rTod5_the_measured_stationary_inverse_of_a_nearly_flat_native_matrix_controls_pressure_and_its_spatial_quadratic
      (fun _:E=>B) 0 p δ δ0.le T U V₀
  refine ⟨neg,fun p Q Hp=>?_,fun p Q=>?_,fun v=>?_⟩
  · have err:|pr p-(1-‖p‖^2)|≤b/2:=by
      refine (e p).1.trans ?_
      have s:‖p‖^2≤J^2:=pow_le_pow_left₀ (norm_nonneg _) Q 2
      refine (mul_le_mul_of_nonneg_left
        (show 1+6*‖p‖+9*‖p‖^2≤M by dsimp [M];linarith) δ0.le).trans ?_
      have x:δ*(2*M)≤b:=(le_div_iff₀ (by positivity)).mp δM
      linarith only [x]
    have up:‖p‖^2≤1-b/2:=by have H:pr p≥b:=bP.trans Hp;linarith only [H,(abs_le.mp err).2]
    by_contra! opposite
    have less:k^2<‖p‖^2:=pow_lt_pow_left₀ opposite k0.le (by decide)
    have kk:1-b/2<k^2:=by dsimp [k];nlinarith only [b0,sq_nonneg b]
    exact (not_lt_of_ge up) (kk.trans less)
  · have l0:0≤l:=(k0.trans kl).le
    have q1:‖p‖≤1:=Q.trans l1.le
    have s1:‖p‖^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) q1 2
    have err:|pr p-(1-‖p‖^2)|≤b/32:=by
      refine (e p).1.trans ?_
      have t:1+6*‖p‖+9*‖p‖^2≤16:=by linarith only [q1,s1]
      exact (mul_le_mul_of_nonneg_left t δ0.le).trans (by linarith only [δb])
    have sq:‖p‖^2≤l^2:=pow_le_pow_left₀ (norm_nonneg _) Q 2
    have lt:l^2≤l:=by nlinarith only [mul_nonneg l0 (sub_nonneg.mpr l1.le)]
    have y:=abs_le.mp err
    constructor
    · dsimp [a]
      dsimp [l] at lt sq
      linarith only [y.1,lt,sq]
    · linarith only [y.2,norm_nonneg p,sq_nonneg ‖p‖,bB]
  · refine le_trans ?_ (e v).2
    exact mul_le_mul_of_nonneg_right (by linarith only [δS]) (sq_nonneg ‖v‖)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_native_inverse_near_the_actual_flat_ADM_matrix_has_its_uniform_true_slot_aperture
#print axioms EMClassification.Tod4.c30rTod5_the_same_old_pressure_and_cartesian_gradient_enter_one_common_convex_measured_metric_slope_chamber
