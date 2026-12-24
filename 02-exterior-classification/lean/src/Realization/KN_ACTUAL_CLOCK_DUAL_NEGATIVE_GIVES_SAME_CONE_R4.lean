import TOD2_REALIZATION_KN_ACTUAL_AXIAL_COMPLETE_SQUARE_R3
import TOD2_REALIZATION_KN_ACTUAL_CUTOFF_TEMPORAL_SQUARE_R3

/-! At every physical Boyer--Lindquist tangent, the exact original
inverse-norm inequality gives the strict clock price. The proof
uses the smooth axial square and includes both poles. -/
namespace EMClassification.KNConverse
open Set Function
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1310000
local notation "S" => (Fin 3→ℝ)

theorem kn_actual_same_axial_cone_with_negative_radial_covector_has_positive_rate
    (P:Parameters) (r dt dr c:ℝ) (n v:S) (N:actualSphereSquare n=1)
    (hr:outer P<r) (dt0:0<dt) (C:actualKNAmbientSphereSquare P r dt dr n v≤0)
    (T:knOriginalTemporalRadialCovectorSquare P r (actualAxisSquare n) c<0) :
    0<dt+c*dr := by
  let s:=actualAxisSquare n
  let B:=azimuthB P r s
  let Sg:=sigma P r s
  let d:=radialDelta P r
  let w:=horizonShift P r s*dt
  let Z:=actualAzimuthSurplus P r s
  have s0:0≤s:=by unfold s actualAxisSquare;positivity
  have s1:s≤1:=by
    unfold s actualAxisSquare
    unfold actualSphereSquare at N
    nlinarith only [N,sq_nonneg (n 2)]
  obtain ⟨r0,d0,SP,BP,dp⟩:=kn_original_bl_exterior_positivity_and_radial_cap P r s hr s0 s1
  have G:0<Sg:=(sq_pos_of_pos r0).trans_le SP
  have B0:0<B:=(pow_pos r0 4).trans_le BP
  have Z0:0≤Z:=by
    unfold Z actualAzimuthSurplus
    apply mul_nonneg (sq_nonneg _)
    unfold radialA
    nlinarith only [dp,mul_nonneg (sq_nonneg P.spin) (sub_nonneg.mpr s1),sq_nonneg r,sq_nonneg P.spin]
  have weighted:=mul_nonpos_of_nonneg_of_nonpos G.le C
  rw [kn_actual_axial_completed_without_pole_division P r dt dr n v N hr] at weighted
  change -d*Sg^2/B*dt^2+Sg^2/d*dr^2+
    Sg^2*actualSphereSquare (fun i=>v i-w*actualAxisTangent n i)+
      Z*(smoothAzimuthSphereForm n v-w*s)^2≤0 at weighted
  simp only [neg_mul,neg_div] at weighted
  have w0 : 0≤actualSphereSquare (fun i=>v i-w*actualAxisTangent n i):=by
    unfold actualSphereSquare
    positivity
  have R : Sg^2/d*dr^2≤d*Sg^2/B*dt^2 := by
    linarith only [weighted,mul_nonneg (sq_nonneg Sg) w0,
      mul_nonneg Z0 (sq_nonneg (smoothAzimuthSphereForm n v-w*s))]
  have R' : dr^2≤d^2/B*dt^2 := by
    have J := (le_div_iff₀ (div_pos (sq_pos_of_pos G) d0)).2
      (by simpa only [mul_comm] using R)
    refine J.trans_eq ?_
    field_simp [G.ne',B0.ne',d0.ne']
    ring
  change (-B/d+d*c^2)/Sg<0 at T
  have T':d*c^2<B/d:=by
    have J: -B/d+d*c^2<0*Sg:= (div_lt_iff₀ G).mp T
    simp only [zero_mul,neg_div] at J
    linarith only [J]
  have L:(d^2/B)*c^2<1:=by
    have E : d*c^2*d<B:=(lt_div_iff₀ d0).1 T'
    rw [show (d^2/B)*c^2=d^2*c^2/B by ring]
    apply (div_lt_iff₀ B0).2
    convert E using 1 <;> ring
  have A:(c*dr)^2<dt^2:=calc
    _=dr^2*c^2:=by ring
    _≤(d^2/B*dt^2)*c^2:=mul_le_mul_of_nonneg_right R' (sq_nonneg c)
    _=(d^2/B*c^2)*dt^2:=by ring
    _<1*dt^2:=mul_lt_mul_of_pos_right L (sq_pos_of_pos dt0)
    _=_:=one_mul _
  have H : |c*dr|<dt:=by
    by_contra! h
    have J:=pow_le_pow_left₀ dt0.le h (2:ℕ)
    rw [sq_abs] at J
    exact (not_lt_of_ge J) A
  linarith only [(abs_lt.mp H).1]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_axial_cone_with_negative_radial_covector_has_positive_rate
