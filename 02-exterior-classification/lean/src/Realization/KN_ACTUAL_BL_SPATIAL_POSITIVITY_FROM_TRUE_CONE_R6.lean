
import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_OBSERVER_CLOCK_R7
import TOD2_REALIZATION_KN_ACTUAL_FULL_NATIVE_OBSERVABLE_PRICE_R2

/-! Positivity on the clock-zero hyperplane comes directly from the
already-proved true causal speed price: adding ε times the very same
dual observer is timelike, and then every native observation must
vanish as ε tends to zero. This avoids a new coordinate frame at a pole. -/
namespace EMClassification.KNConverse
open Set Function
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3800

theorem kn_actual_bl_bilinear_is_symmetric
    (a b δ:ℝ) (n:Fin 3→ℝ) (u v:KNModelVelocity) :
    knActualWholeSphereExteriorBilinear a b δ n u v=knActualWholeSphereExteriorBilinear a b δ n v u := by
  rw [(kn_actual_bundled_whole_sphere_metrics_read_exactly a b δ 1 n u v).1,
    (kn_actual_bundled_whole_sphere_metrics_read_exactly a b δ 1 n v u).1]
  unfold wholeSphereKNExteriorMetric wholeSphereKNAngularPart
  dsimp only
  ring

def knActualNativeObservableVelocity (v:KNModelVelocity) (i:Fin 5) : ℝ :=
  knActualNativeObservable v.1.1 v.1.2 v.2 i

theorem kn_actual_bl_native_velocity_equal_zero_from_own_slots (v:KNModelVelocity)
    (H:∀i,knActualNativeObservableVelocity v i=0) : v=0 := by
  exact Prod.ext (Prod.ext (H 0) (H 1)) (funext fun i=>H i.succ.succ)

theorem kn_actual_bl_native_slots_add_and_scale (u v:KNModelVelocity) (ε:ℝ) (i:Fin 5) :
    knActualNativeObservableVelocity (u+ε • v) i=
      knActualNativeObservableVelocity u i+ε*knActualNativeObservableVelocity v i := by
  refine Fin.cases rfl (fun j=>?_) i
  exact Fin.cases rfl (fun _=>rfl) j

theorem kn_actual_bl_spatial_square_strict_on_true_clock_kernel
    (P:Parameters) (r:ℝ) (n:Fin 3→ℝ)
    (N:actualSphereSquare n=1) (out:outer P<r)
    (v:KNModelVelocity) (t0:v.1.1=0) (v0:v≠0) :
    0<knActualWholeSphereExteriorBilinear (radialA P r) P.spin (radialDelta P r) n v v := by
  by_contra! C
  let Z:=knActualBLObserverSlots P r n
  let B:=knActualWholeSphereExteriorBilinear (radialA P r) P.spin (radialDelta P r) n
  obtain ⟨K0,Ev⟩:=kn_actual_BL_observer_is_true_negative_clock_pairing P r n v N out
  obtain ⟨_,Ez⟩:=kn_actual_BL_observer_is_true_negative_clock_pairing P r n Z N out
  have E₁ : B v Z=0 := by rw [show B v Z=_ from Ev,t0,mul_zero]
  have E₂ : B Z v=0 :=
    (kn_actual_bl_bilinear_is_symmetric (radialA P r) P.spin (radialDelta P r) n Z v).trans E₁
  have Ez0 : B Z Z<0 := by
    change B Z Z=-(radialDelta P r*sigma P r (actualAxisSquare n)/azimuthB P r (actualAxisSquare n))*1 at Ez
    rw [Ez,mul_one]
    exact neg_neg_of_pos K0
  have aug (ε:ℝ) (ep:0<ε) : B (v+ε • Z) (v+ε • Z)≤0 := by
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,E₁,E₂,mul_zero,zero_add,add_zero]
    have V : ε*(ε*B Z Z)≤0 := mul_nonpos_of_nonneg_of_nonpos ep.le
      (mul_nonpos_of_nonneg_of_nonpos ep.le Ez0.le)
    linarith only [C,V]
  apply v0
  apply kn_actual_bl_native_velocity_equal_zero_from_own_slots v
  intro i
  let a:=knActualNativeObservableVelocity v i
  let b:=knActualNativeObservableVelocity Z i
  let K:=knActualNativeObservableClockCost P
  have Kp : 0≤K := kn_actual_native_observable_clock_cost_nonnegative P
  by_contra h
  have A0 : 0 < |a| := abs_pos.mpr h
  let ε:ℝ:=|a|/(2*(K+|b|+1))
  have D : 0<2*(K+|b|+1) := by positivity
  have ep : 0<ε := div_pos A0 D
  let u:=v+ε • Z
  have dt : u.1.1=ε := by
    change v.1.1+ε*1=ε
    rw [t0,mul_one,zero_add]
  have H := kn_actual_five_native_observables_speed_from_same_physical_cone P r u.1.1 u.1.2 n u.2
    N out (dt.symm ▸ ep) (by rw [←kn_actual_whole_sphere_BL_metric_is_same_causal_square P r n u N]; exact aug ε ep) i
  change |knActualNativeObservableVelocity (v+ε • Z) i|≤K*u.1.1 at H
  rw [kn_actual_bl_native_slots_add_and_scale,dt] at H
  change |a+ε*b|≤K*ε at H
  have T : |a|≤(K+|b|)*ε := calc
    |a|=|(a+ε*b)-ε*b| := by rw [add_sub_cancel_right]
    _≤|a+ε*b|+|ε*b| := by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (a+ε*b) 0 (ε*b)
    _≤K*ε+ε*|b| := by rw [abs_mul,abs_of_pos ep]; exact add_le_add H le_rfl
    _=_ := by ring
  have L : K+|b|<2*(K+|b|+1) := by linarith only [Kp,abs_nonneg b]
  have U := mul_lt_mul_of_pos_right L ep
  have Eq : (2*(K+|b|+1))*ε=|a| := by
    unfold ε
    calc
      _ = |a|/(2*(K+|b|+1))*(2*(K+|b|+1)) := mul_comm _ _
      _ = _ := div_mul_cancel₀ _ D.ne'
  rw [Eq] at U
  exact (not_lt_of_ge T) U

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_bl_bilinear_is_symmetric
#print axioms EMClassification.KNConverse.kn_actual_bl_native_velocity_equal_zero_from_own_slots
#print axioms EMClassification.KNConverse.kn_actual_bl_native_slots_add_and_scale
#print axioms EMClassification.KNConverse.kn_actual_bl_spatial_square_strict_on_true_clock_kernel
