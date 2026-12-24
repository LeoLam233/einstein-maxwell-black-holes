import TOD2_REALIZATION_KN_ACTUAL_COLLAR_CLOCK_KERNEL_POSITIVE_R3
import TOD2_REALIZATION_ACTUAL_CLOCK_WITH_NONDUAL_TIMELIKE_OBSERVER_R2

/-! The signed physical metric itself fixes both the causal clock
and a smooth family of timelike vectors across the root. This is
uniform in the whole original sphere and independent of Δ⁻¹. -/
namespace EMClassification.KNConverse
open Set Function Filter ConverseGlue
open scoped BigOperators Topology
noncomputable section
set_option autoImplicit false
local notation "E" => KNModelVelocity
local notation "W" => SpaceTimeModel

def knNativeSignedClock (ε:ℝ) : E→L[ℝ]ℝ :=
  knActualVelocityTime-ε • knActualVelocityRadius

def knNativeRegularSignedObserver (A a ε:ℝ) (n:Fin 3→ℝ) : E :=
  ((1,-ε),fun i=>a/A*actualAxisTangent n i)

theorem kn_actual_signed_native_metric_symmetric (A a Δ ε:ℝ) (n:Fin 3→ℝ) (v w:E) :
    knActualWholeSphereSignedBilinear A a Δ ε n v w=
      knActualWholeSphereSignedBilinear A a Δ ε n w v := by
  rw [(kn_actual_bundled_whole_sphere_metrics_read_exactly A a Δ ε n v w).2,
    (kn_actual_bundled_whole_sphere_metrics_read_exactly A a Δ ε n w v).2]
  unfold wholeSphereKNSignedCollarMetric wholeSphereKNAngularPart
  dsimp only
  ring

theorem kn_actual_signed_original_tangent_slots_are_temporal_at_all_poles
    (A a Δ ε:ℝ) (n:Fin 3→ℝ) (Ap:0<A) (Sp:0<wholeSphereSigma A a n)
    (N:actualSphereSquare n=1) (ε2:ε^2=1) (near:-A<Δ) :
    let V:=knNativeRegularSignedObserver A a ε n
    knNativeSignedClock ε V=2∧
    knActualWholeSphereSignedBilinear A a Δ ε n V V =
      -(wholeSphereSigma A a n/A)*(2+Δ/A)∧
    knActualWholeSphereSignedBilinear A a Δ ε n V V<0 := by
  intro V
  let σ:=wholeSphereSigma A a n
  have t : V.1.1=1 := rfl
  have r : V.1.2= -ε := rfl
  have K : knNativeShiftedSphereVelocity A a n V=0 := by
    funext i
    simp [knNativeShiftedSphereVelocity,V,knNativeRegularSignedObserver]
  have L : knNativeSignedClock ε V=2 := by
    change V.1.1-ε*V.1.2=2
    rw [t,r]
    nlinarith only [ε2]
  have ⟨G,η⟩:=kn_native_angular_square_is_exact_same_radial_rotation A a n V Ap.ne' Sp.ne' N
  have G0 : wholeSphereKNAngularPart A a n V V=0 := by
    change wholeSphereKNAngularPart A a n V V=
      σ*knNativeSphereEuclideanSquare (knNativeShiftedSphereVelocity A a n V)+
        (a^2*(A+σ)/σ)* (smoothAzimuthSphereForm n (knNativeShiftedSphereVelocity A a n V))^2 at G
    simpa [K,knNativeSphereEuclideanSquare,smoothAzimuthSphereForm] using G
  have eta : wholeSphereKNeta a n V=σ/A := by
    change wholeSphereKNeta a n V=σ/A*V.1.1-
      a*smoothAzimuthSphereForm n (knNativeShiftedSphereVelocity A a n V) at η
    simpa [K,t,smoothAzimuthSphereForm] using η
  have Q : knActualWholeSphereSignedBilinear A a Δ ε n V V= -(σ/A)*(2+Δ/A) := by
    rw [(kn_actual_bundled_whole_sphere_metrics_read_exactly A a Δ ε n V V).2]
    unfold wholeSphereKNSignedCollarMetric
    change (-Δ)/σ*wholeSphereKNeta a n V*wholeSphereKNeta a n V+
      ε*(wholeSphereKNeta a n V*V.1.2+wholeSphereKNeta a n V*V.1.2)+
      wholeSphereKNAngularPart A a n V V=_
    rw [eta,r,G0,add_zero]
    have σ0:σ≠0:=Sp.ne'
    field_simp [Ap.ne',σ0]
    ring_nf
    simp only [ε2]
    ring
  have q : -1<Δ/A := (lt_div_iff₀ Ap).2 (by simpa only [neg_mul,one_mul] using near)
  exact ⟨L,Q,Q.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos Sp Ap)) (by linarith))⟩

theorem kn_actual_signed_original_tangent_has_whole_time_orientation_and_signature
    (A a Δ ε:ℝ) (n:Fin 3→ℝ) (Ap:0<A) (Sp:0<wholeSphereSigma A a n)
    (N:actualSphereSquare n=1) (ε2:ε^2=1) (near:-A<Δ) (small:Δ≤A/2)
    (J:W→L[ℝ]E) (Jinj:Injective J) (v:W)
    (EJ:J v=knNativeRegularSignedObserver A a ε n) :
    let g:W→L[ℝ]W→L[ℝ]ℝ:=
      ((ContinuousLinearMap.compL ℝ W E ℝ).flip J).comp
        ((knActualWholeSphereSignedBilinear A a Δ ε n).comp J)
    let clock:W→L[ℝ]ℝ:=(knNativeSignedClock ε).comp J
    g v v<0 ∧ (∃ S:W≃L[ℝ]W,∀u w,g u w= -(S u 0*S w 0)+∑i:Ix3,S u i.succ*S w i.succ) ∧
      (∀u,u≠0→g u u≤0→(g u v<0↔0<clock u)) := by
  intro g clock
  obtain ⟨L,_,T⟩:=kn_actual_signed_original_tangent_slots_are_temporal_at_all_poles A a Δ ε n
    Ap Sp N ε2 near
  have T₀:g v v<0 := by
    change knActualWholeSphereSignedBilinear A a Δ ε n (J v) (J v)<0
    rwa [EJ]
  have L₀:0<clock v := by
    change 0<knNativeSignedClock ε (J v)
    rw [EJ,L]
    norm_num
  refine ⟨T₀,actual_clock_positive_kernel_and_nondual_negative_line_are_lorentz g clock v T₀ L₀
    (fun u w=>kn_actual_signed_native_metric_symmetric A a Δ ε n (J u) (J w)) ?_⟩
  intro u h u0
  have Z : (J u).1.1=ε*(J u).1.2 := sub_eq_zero.mp h
  have J0:J u≠0 := fun ho=>u0 (Jinj (ho.trans (map_zero J).symm))
  exact kn_actual_signed_native_clock_kernel_is_strictly_spacelike A a Δ ε n (J u)
    Ap Sp N ε2 small Z J0

theorem kn_actual_signed_radial_band_from_same_outer_root
    (P:Parameters) (R:ℝ) (R0:0<R) (RΔ:radialDelta P R=0) :
    ∃ ρ>0,∀ r∈Ioo (R-ρ) (R+ρ),
      0<r ∧ -radialA P r<radialDelta P r ∧ radialDelta P r≤radialA P r/2 ∧
      ∀ n:Fin 3→ℝ,0<wholeSphereSigma (radialA P r) P.spin n := by
  have D : Continuous (radialDelta P) := by
    change Continuous (fun r:ℝ=>radialDelta P r)
    simp only [radialDelta,radialA]
    fun_prop
  have A : Continuous (radialA P) := by
    unfold radialA
    fun_prop
  have A0 : 0<radialA P R := by
    unfold radialA
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos R0) (sq_nonneg _)
  have tp : ∀ᶠ r:ℝ in 𝓝 R,0<r:=Ioi_mem_nhds R0
  have lo : ∀ᶠ r in 𝓝 R,-radialA P r<radialDelta P r :=
    A.neg.continuousAt.eventually_lt D.continuousAt (by rw [RΔ];exact neg_neg_of_pos A0)
  have hi : ∀ᶠ r in 𝓝 R,radialDelta P r<radialA P r/2 :=
    D.continuousAt.eventually_lt (A.div_const 2).continuousAt (by rw [RΔ];positivity)
  have h : {r|0<r∧ -radialA P r<radialDelta P r∧ radialDelta P r<radialA P r/2}∈𝓝 R :=
    tp.and (lo.and hi)
  obtain ⟨ρ,ρ0,H⟩:=Metric.mem_nhds_iff.mp h
  refine ⟨ρ,ρ0,?_⟩
  intro r hr
  have M : r∈Metric.ball R ρ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [hr.1,hr.2]
  obtain ⟨R0,D1,D2⟩:=H M
  refine ⟨R0,D1,D2.le,fun n=>?_⟩
  have S : wholeSphereSigma (radialA P r) P.spin n=r^2+P.spin^2*(n 2)^2 := by
    unfold wholeSphereSigma radialA
    ring
  rw [S]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos R0) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_signed_native_metric_symmetric
#print axioms EMClassification.KNConverse.kn_actual_signed_original_tangent_slots_are_temporal_at_all_poles
#print axioms EMClassification.KNConverse.kn_actual_signed_original_tangent_has_whole_time_orientation_and_signature
#print axioms EMClassification.KNConverse.kn_actual_signed_radial_band_from_same_outer_root
