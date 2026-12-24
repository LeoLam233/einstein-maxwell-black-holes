import TOD2_REALIZATION_MP_ACTUAL_SIGNED_OBSERVER_AND_DUAL_CLOCK_UNIFORM_R6
import TOD2_REALIZATION_ACTUAL_CLOCK_WITH_NONDUAL_TIMELIKE_OBSERVER_R2

/-! Same original MP radial observer, genuine Lorentz cone and
true clock covector. No pole-axis column is dropped: the
actual five observations remain injective on the real tangent. -/
namespace EMClassification.MPCenters
open Set Function KNConverse ConverseGlue
open scoped BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
local notation "E" => SpaceTimeModel
local notation "W" => KNModelVelocity
variable {k:ℕ}

def mpActualSignedNativeClock (ε C:ℝ) : W→L[ℝ]ℝ :=
  knActualVelocityTime-(ε*C) • knActualVelocityRadius

theorem mp_actual_signed_true_clock_kernel_positive_and_future_cone
    (P:MPCenters k) (i:Fin k) (ε C:ℝ) (eps:ε^2=1) (C0:0<C)
    (x:ℝ×Spatial) (den:P.mpSignedCollarDenominator i x≠0)
    (R:0<P.mpActualSignedRadialKernelCoefficient i ε C x)
    (B:E→L[ℝ]E→L[ℝ]ℝ) (J:E→L[ℝ]W) (J0:Injective J)
    (read:∀u v:E,B u v=P.mpActualSignedNativeMetric i ε x (J u) (J v))
    (v:E) (V:J v=((C,-ε),0)) (N:B v v<0) :
    (∃A:E≃L[ℝ]E,∀u w,B u w= -(A u 0*A w 0)+∑j:Ix3,A u j.succ*A w j.succ) ∧
    (∀u:E,mpActualSignedNativeClock ε C (J u)=0→u≠0→0<B u u)∧
    ∀u:E,u≠0→B u u≤0→(B u v<0↔0<mpActualSignedNativeClock ε C (J u)) := by
  let l:=(mpActualSignedNativeClock ε C).comp J
  have lread (w:E) : l w=(J w).1.1-ε*C*(J w).1.2:=rfl
  have L : 0<l v := by
    rw [lread,V]
    change 0<C-ε*C*(-ε)
    nlinarith only [C0,congrArg (fun t:ℝ=>t*C) eps]
  have S (a b:E):B a b=B b a := by
    rw [read,read]
    unfold mpActualSignedNativeMetric mpSignedActualRadialTime spatialDot
    simp only [Fin.sum_univ_three]
    ring
  have P₀ (u:E) (lp:l u=0) (u0:u≠0):0<B u u := by
    let U:=J u
    let b:=U.1.2
    let c:=P.mpActualSignedRadialKernelCoefficient i ε C x
    let A:=P.mpSignedCollarMetricAngular i x
    have a : U.1.1=ε*C*b := by
      change U.1.1-ε*C*b=0 at lp
      exact sub_eq_zero.mp lp
    have AC : 0<A:=sq_pos_of_ne_zero den
    have Q : B u u=c*b^2+A*spatialDot U.2 U.2 := by
      rw [read]
      unfold mpActualSignedNativeMetric mpSignedActualRadialTime
      change P.mpSignedCollarMetricTime i x*U.1.1*U.1.1+
        P.mpSignedCollarMetricCross i ε x*(U.1.1*b+b*U.1.1)+
        P.mpSignedCollarMetricRadial i x*b*b+A*spatialDot U.2 U.2=_
      rw [a]
      unfold c mpActualSignedRadialKernelCoefficient
      ring
    have d : 0≤spatialDot U.2 U.2 := Finset.sum_nonneg (fun _ _=>mul_self_nonneg _)
    rw [Q]
    by_cases b0:b=0
    · have hn : U.2≠0 := by
        intro G
        have row : U.1.1=0 := by rw [a,b0,mul_zero]
        have zero : U=((0,0),0) := Prod.ext (Prod.ext row b0) G
        exact u0 (J0 (zero.trans (map_zero J).symm))
      have w : 0<spatialDot U.2 U.2 := by
        by_contra! K
        have zero := le_antisymm K d
        apply hn
        funext j
        have k : U.2 j*U.2 j≤spatialDot U.2 U.2 :=
          Finset.single_le_sum (f:=fun j:Ix3=>U.2 j*U.2 j) (fun j _=>mul_self_nonneg _) (Finset.mem_univ _)
        rw [zero] at k
        exact mul_self_eq_zero.mp (le_antisymm k (mul_self_nonneg _))
      rw [b0,zero_pow (by norm_num),mul_zero,zero_add]
      exact mul_pos AC w
    · exact add_pos_of_pos_of_nonneg (mul_pos R (sq_pos_of_ne_zero b0)) (mul_nonneg AC.le d)
  have Z := actual_clock_positive_kernel_and_nondual_negative_line_are_lorentz B l v N L S P₀
  exact ⟨Z.1,P₀,Z.2⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_signed_true_clock_kernel_positive_and_future_cone
