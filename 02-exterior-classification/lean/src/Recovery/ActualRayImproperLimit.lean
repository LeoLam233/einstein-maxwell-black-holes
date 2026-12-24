import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Actual Banach-valued FTC at the two physical ends. The result can
be applied to a Cartesian derivative along a ray (power tail) or
to the developing map along an inner cylinder (exponential tail). -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem actual_recovery_ray_limit_integrable
    (f d : ℝ→E) (r₀ : ℝ) (dc : ContinuousOn d (Ici r₀))
    (der : ∀ t≥r₀,HasDerivAt f (d t) t) (din : IntegrableOn d (Ioi r₀)) :
    ∃ L : E,Tendsto f atTop (𝓝 L) ∧
      ∀ r≥r₀,‖f r-L‖≤∫ t in Ioi r,‖d t‖ := by
  have lim (r : ℝ) (hr : r₀≤r) :
      Tendsto f atTop (𝓝 (f r+(∫ t in Ioi r,d t))) := by
    have I : IntegrableOn d (Ioi r) := din.mono_set (Ioi_subset_Ioi hr)
    have T := intervalIntegral_tendsto_integral_Ioi r I tendsto_id
    apply (T.const_add (f r)).congr'
    filter_upwards [eventually_ge_atTop r] with s hs
    have U : [[r,s]]⊆Ici r₀ := by
      rw [uIcc_of_le hs]
      exact fun t ht=>hr.trans ht.1
    have A : IntervalIntegrable d volume r s := (dc.mono U).intervalIntegrable
    have Z := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=f) (f':=d) (a:=r) (b:=s) (fun y hy=>der y (U hy)) A
    change f r+(∫ y in r..s,d y)=f s
    rw [Z]
    abel
  refine ⟨f r₀+(∫ t in Ioi r₀,d t),lim r₀ le_rfl,?_⟩
  intro r hr
  rw [tendsto_nhds_unique (lim r₀ le_rfl) (lim r hr)]
  have E : f r-(f r+(∫ t in Ioi r,d t))= -(∫ t in Ioi r,d t) := by abel
  rw [E,norm_neg]
  exact norm_integral_le_integral_norm _

theorem actual_recovery_ray_limit_power
    (f d : ℝ→E) (p C R : ℝ) (hp : p< -1) (_hC : 0≤C) (hR : 0<R)
    (dc : ContinuousOn d (Ici R)) (der : ∀ s≥R,HasDerivAt f (d s) s)
    (bound : ∀ s≥R,‖d s‖≤C*s^p) :
    ∃ L : E,Tendsto f atTop (𝓝 L) ∧
      ∀ r≥R,‖f r-L‖≤C*(-r^(p+1)/(p+1)) := by
  have pInt (r : ℝ) (hr : R≤r) : IntegrableOn (fun t : ℝ=>C*t^p) (Ioi r) :=
    ((integrableOn_Ioi_rpow_iff (hR.trans_le hr)).2 hp).const_mul C
  have dint : IntegrableOn d (Ioi R) := by
    refine (pInt R le_rfl).mono' ?_ ?_
    · exact (dc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · exact (ae_restrict_mem measurableSet_Ioi).mono (fun t ht=>bound t ht.le)
  obtain ⟨L,hL,T⟩ := actual_recovery_ray_limit_integrable f d R dc der dint
  refine ⟨L,hL,?_⟩
  intro r hr
  refine (T r hr).trans ?_
  have Q : (∫ t in Ioi r,‖d t‖)≤∫ t in Ioi r,C*t^p :=
    setIntegral_mono_on ((dint.mono_set (Ioi_subset_Ioi hr)).norm) (pInt r hr)
      measurableSet_Ioi (fun t ht=>bound t (hr.trans (show r<t from ht).le))
  rw [integral_const_mul,integral_Ioi_rpow_of_lt hp (hR.trans_le hr)] at Q
  exact Q

#print axioms actual_recovery_ray_limit_integrable
#print axioms actual_recovery_ray_limit_power
end
end EMClassification.Tod3.Recovery
