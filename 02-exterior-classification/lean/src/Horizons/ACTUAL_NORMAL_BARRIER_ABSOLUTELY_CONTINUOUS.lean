import GEODESIC_ACTUAL_NORMAL_BARRIER_R2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open Set Filter MeasureTheory
namespace EMClassification

/-- First-exit version of the normal cone comparison. F is the
squared radial length; H is its endpoint velocity paired with the
time orientation. Strict negativity of F rules out H = 0, and a
strictly negative derivative only on the open cone already suffices.
No derivative is requested at an original endpoint. -/
theorem actual_future_barrier_absolutely_continuous {a b : ℝ} {F H : ℝ → ℝ}
    (hf : ContinuousOn F (Icc a b)) (hh : ContinuousOn H (Icc a b))
    (h0 : F a < 0) (h1 : H a < 0)
    (hne : ∀ t ∈ Icc a b, F t < 0 → H t ≠ 0)
    (hAC : ∀ r ∈ Icc a b, AbsolutelyContinuousOnInterval F a r)
    (hd : ∀ᵐ t ∂volume, t ∈ Ioo a b → F t < 0 → H t < 0 → deriv F t ≤ 0) :
    ∀ t ∈ Icc a b, F t < 0 ∧ H t < 0 := by
  let m := fun t => max (F t) (H t)
  have ha : m a < 0 := max_lt h0 h1
  let K := Icc a b ∩ m ⁻¹' Ici 0
  have he : K = (Icc a b ∩ F ⁻¹' Ici 0) ∪ (Icc a b ∩ H ⁻¹' Ici 0) := by
    ext s
    simp only [K,m,mem_inter_iff,mem_preimage,mem_Ici,le_max_iff,mem_union,and_or_left]
  have hc : IsClosed K := by
    rw [he]
    exact (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union
      (hh.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset hc inter_subset_left
  intro t ht
  rw [← max_lt_iff]
  change m t < 0
  by_contra! ht0
  obtain ⟨r,hr,hmin⟩ := hk.exists_isMinOn (show K.Nonempty from ⟨t,ht,ht0⟩) continuousOn_id
  have hr0 : a < r := lt_of_le_of_ne hr.1.1 (fun e => (not_le_of_gt ha) (e.symm ▸ hr.2))
  have hsub : Icc a r ⊆ Icc a b := Icc_subset_Icc le_rfl hr.1.2
  have hNe : ∀ᵐ s : ℝ ∂volume, s ≠ r := by
    rw [ae_iff]
    simp
  have hInner : ∀ᵐ s ∂volume.restrict (Ioc a r), deriv F s ≤ 0 := by
    filter_upwards [ae_restrict_of_ae hd,ae_restrict_of_ae hNe,ae_restrict_mem measurableSet_Ioc] with s hs hneR hsr
    have hsR : s < r := lt_of_le_of_ne hsr.2 hneR
    have hsb : s ∈ Ioo a b := ⟨hsr.1,hsR.trans_le hr.1.2⟩
    have hms : m s < 0 := by
      by_contra! hn
      exact (not_le_of_gt hsR) (hmin (show s ∈ K from ⟨Ioo_subset_Icc_self hsb,hn⟩))
    exact hs hsb (lt_of_le_of_lt (le_max_left _ _) hms) (lt_of_le_of_lt (le_max_right _ _) hms)
  have hAbs := hAC r hr.1
  have hInt : IntegrableOn (deriv F) (Ioc a r) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le).mp hAbs.intervalIntegrable_deriv
  have hLe : ∫ s in a..r, deriv F s ≤ 0 := by
    rw [intervalIntegral.integral_of_le hr0.le]
    simpa using integral_mono_ae hInt (integrable_const (c := (0:ℝ))) hInner
  have h := hAbs.integral_deriv_eq_sub
  have hfneg : F r < 0 := by linarith only [hLe,h,h0]
  have hhr : H r < 0 := by
    by_contra! h
    have hpos : 0 < H r := lt_of_le_of_ne h (hne r hr.1 hfneg).symm
    obtain ⟨u,hu,he⟩ := intermediate_value_Ioo hr0.le (hh.mono hsub)
      (show (0:ℝ) ∈ Ioo (H a) (H r) from ⟨h1,hpos⟩)
    have hum : 0 ≤ m u := he.ge.trans (le_max_right _ _)
    exact (not_le_of_gt hu.2) (hmin (show u ∈ K from ⟨hsub (Ioo_subset_Icc_self hu),hum⟩))
  exact (not_le_of_gt (max_lt hfneg hhr)) hr.2

end EMClassification
#print axioms EMClassification.actual_future_barrier_absolutely_continuous
