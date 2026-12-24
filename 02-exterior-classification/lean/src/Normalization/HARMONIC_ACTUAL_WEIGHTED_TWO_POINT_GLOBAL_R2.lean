import TOD2_NORM_ACTUAL_HARMONIC_WEIGHTED_PERTURBATION

/-! A radius-sized two-point estimate plus genuine spatial decay
gives the original globally capped weighted Hölder norm, with the
smaller of the physical radii, never a fixed test direction. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_uncapped_source_price
    (p α A:ℝ) (f:SpaceModel→ℝ) (A0:0≤A) (H:NormHarmonicSourcePrice p α A f) :
    normWeightedHolderSource (fun y=>normHarmonicRadius y^(-p))
      (fun y z=>(min (normHarmonicRadius y) (normHarmonicRadius z))^(-p-α)*‖y-z‖^α) A f := by
  refine ⟨H.1,?_⟩
  intro y z
  let s := min (normHarmonicRadius y) (normHarmonicRadius z)
  have S : 0<s := lt_min (norm_harmonic_radius_positive y) (norm_harmonic_radius_positive z)
  have T := H.2 y z
  change |f y-f z|≤A*(s^(-p)*min 1 ((‖y-z‖/s)^α)) at T
  refine T.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg S.le _)) A0).trans_eq ?_)
  change A*(s^(-p)*(‖y-z‖/s)^α)=A*(s^(-p-α)*‖y-z‖^α)
  rw [Real.div_rpow (norm_nonneg _) S.le,div_eq_mul_inv,←Real.rpow_neg S.le,
    show -p-α= -p+(-α) by ring,Real.rpow_add S]
  ring

theorem norm_actual_harmonic_global_price_from_scaled_near
    (u:SpaceModel→ℝ) (p α κ A B:ℝ) (p0:0≤p) (a:0≤α) (K:1≤κ)
    (A0:0≤A) (B0:0≤B)
    (V:∀x,|u x|≤A*normHarmonicRadius x^(-p))
    (H:∀x y,‖x-y‖≤normHarmonicRadius x/κ→
      |u x-u y|≤B*(normHarmonicRadius x^(-p)*(‖x-y‖/normHarmonicRadius x)^α)) :
    NormHarmonicSourcePrice p α (A+B+2*A*κ^α) u := by
  let C := A+B+2*A*κ^α
  have K0 : 0<κ := lt_of_lt_of_le zero_lt_one K
  have Kn : 0≤κ^α := Real.rpow_nonneg K0.le _
  have CA : A≤C := by unfold C;nlinarith only [A0,B0,mul_nonneg A0 Kn]
  have CB : B≤C := by unfold C; nlinarith only [A0,B0,mul_nonneg A0 Kn]
  have CK : 2*A*κ^α≤C := by unfold C;linarith only [A0,B0]
  refine ⟨fun x=>(V x).trans (mul_le_mul_of_nonneg_right CA (Real.rpow_nonneg (norm_harmonic_radius_positive x).le _)),?_⟩
  have near (x y:SpaceModel) (xy:normHarmonicRadius x≤normHarmonicRadius y) :
      |u x-u y|≤C*normHarmonicPairPower p α x y := by
    let s := normHarmonicRadius x
    have s0 : 0<s := norm_harmonic_radius_positive x
    let d := ‖x-y‖/s
    have d0 : 0≤d := div_nonneg (norm_nonneg _) s0.le
    have P : normHarmonicPairPower p α x y=s^(-p)*min 1 (d^α) := by
      unfold normHarmonicPairPower d s
      rw [min_eq_left xy]
    rw [P]
    by_cases Z:‖x-y‖≤s/κ
    · have dq : d≤κ⁻¹ := by unfold d;rw [div_le_iff₀ s0];convert Z using 1;ring
      have d1 : d≤1 := dq.trans (inv_le_one_of_one_le₀ K)
      have t : d^α≤1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow d0 d1 a
      rw [min_eq_right t]
      exact (H x y Z).trans (mul_le_mul_of_nonneg_right CB (by positivity))
    · have dq : κ⁻¹≤d := by unfold d;rw [le_div_iff₀ s0];convert (le_of_not_ge Z) using 1;ring
      have Kα : 1≤κ^α := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one K a
      have invK : (κ^α)⁻¹≤min 1 (d^α) := by
        apply le_min (inv_le_one_of_one_le₀ Kα)
        rw [←Real.inv_rpow K0.le]
        exact Real.rpow_le_rpow (inv_nonneg.mpr K0.le) dq a
      have D := (abs_sub (u x) (u y)).trans (add_le_add (V x) (V y))
      have Y : normHarmonicRadius y^(-p)≤s^(-p) :=
        Real.rpow_le_rpow_of_nonpos s0 xy (neg_nonpos.mpr p0)
      have J : (κ^α)*(κ^α)⁻¹=1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos K0 _).ne'
      calc
        _≤2*A*s^(-p) := (D.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left Y A0))).trans_eq (by ring)
        _=(2*A*κ^α)*(s^(-p)*(κ^α)⁻¹) := by rw [show (2*A*κ^α)*(s^(-p)*(κ^α)⁻¹)=
          2*A*s^(-p)*((κ^α)*(κ^α)⁻¹) by ring,J,mul_one]
        _≤C*(s^(-p)*min 1 (d^α)) :=
          mul_le_mul CK (mul_le_mul_of_nonneg_left invK (Real.rpow_nonneg s0.le _))
            (by positivity) (by unfold C;positivity)
  intro x y
  rcases le_total (normHarmonicRadius x) (normHarmonicRadius y) with Hxy|Hyx
  · exact near x y Hxy
  · rw [abs_sub_comm,show normHarmonicPairPower p α x y=normHarmonicPairPower p α y x by
      unfold normHarmonicPairPower;rw [min_comm,norm_sub_rev]]
    exact near y x Hyx

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_uncapped_source_price
#print axioms EMClassification.norm_actual_harmonic_global_price_from_scaled_near
