import TOD6_OTHER_END_ACTUAL_INTRINSIC_PROJECTED_ROOT_PRESSURE_FROM_SAME_ROOM
open Filter Set Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Both continued physical pressures have the same value at a switch.
Continuity of the actual pressure therefore needs no uniform estimate
and can be obtained before choosing the global projection axis. -/
theorem other_end_actual_same_pressure_continuity_at_root_switch
    {Y : Type*} [TopologicalSpace Y] (z : Y) (s t u v p : Y → ℝ)
    (hS : ContinuousAt s z) (hT : ContinuousAt t z)
    (hU : ContinuousAt u z) (hV : ContinuousAt v z)
    (hTie : s z = t z → u z = v z)
    (hRead : ∀ᶠ y in 𝓝 z, p y = if t y ≤ s y then u y else v y) :
    ContinuousAt p z := by
  have hRead₀ := hRead.self_of_nhds
  rcases lt_trichotomy (s z) (t z) with hLt|hEq|hGt
  · have hSign : ∀ᶠ y in 𝓝 z, s y < t y :=
      (hS.sub hT).tendsto.eventually (Iio_mem_nhds (sub_neg.mpr hLt)) |>.mono
        (fun _ h => sub_neg.mp h)
    have hPv : p =ᶠ[𝓝 z] v := by
      filter_upwards [hRead,hSign] with y hy hs
      exact hy.trans (ite_eq_right (not_le.mpr hs))
    change Tendsto p (𝓝 z) (𝓝 (p z))
    rw [hPv.self_of_nhds]
    exact hV.tendsto.congr' hPv.symm
  · have hUV := hTie hEq
    have hP : p z = u z := hRead₀.trans (ite_eq_left hEq.ge)
    change Tendsto p (𝓝 z) (𝓝 (p z))
    rw [hP]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hUb := Metric.tendsto_nhds.mp hU.tendsto ε hε
    have hVb := Metric.tendsto_nhds.mp hV.tendsto ε hε
    filter_upwards [hRead,hUb,hVb] with y hy hu hv
    by_cases h : t y ≤ s y
    · simpa only [hy,ite_eq_left h] using hu
    · simpa only [hy,ite_eq_right h,hUV] using hv
  · have hSign : ∀ᶠ y in 𝓝 z, t y < s y :=
      (hT.sub hS).tendsto.eventually (Iio_mem_nhds (sub_neg.mpr hGt)) |>.mono
        (fun _ h => sub_neg.mp h)
    have hPu : p =ᶠ[𝓝 z] u := by
      filter_upwards [hRead,hSign] with y hy hs
      exact hy.trans (ite_eq_left hs.le)
    change Tendsto p (𝓝 z) (𝓝 (p z))
    rw [hPu.self_of_nhds]
    exact hU.tendsto.congr' hPu.symm

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_pressure_continuity_at_root_switch
