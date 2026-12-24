import TOD2_REALIZATION_KN_ACTUAL_COTURNED_TIMELIKE_RADIAL_R4
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The original angular drift gives an actual integrated
phase on the true affine radial segment in either direction. -/
namespace EMClassification.KNConverse
open Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section
set_option autoImplicit false

def knActualRadialPathRadius (r₀ r₁ t:ℝ) := r₀+t*(r₁-r₀)
def knActualRadialPathCut (t:ℝ) := max 0 (min 1 t)

theorem kn_actual_radial_path_cut_in_Icc (t:ℝ) :
    knActualRadialPathCut t∈Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem kn_actual_radial_path_cut_eq {t:ℝ} (ht:t∈Icc (0:ℝ) 1) :
    knActualRadialPathCut t=t := by
  unfold knActualRadialPathCut
  rw [min_eq_right ht.2,max_eq_right ht.1]

theorem kn_actual_radial_path_radius_in_Icc (r₀ r₁ t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
    knActualRadialPathRadius r₀ r₁ t∈Icc (min r₀ r₁) (max r₀ r₁) := by
  have a := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (min_le_left r₀ r₁))
  have b := mul_nonneg ht.1 (sub_nonneg.mpr (min_le_right r₀ r₁))
  have d := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (le_max_left r₀ r₁))
  have e := mul_nonneg ht.1 (sub_nonneg.mpr (le_max_right r₀ r₁))
  change min r₀ r₁≤r₀+t*(r₁-r₀) ∧ r₀+t*(r₁-r₀)≤max r₀ r₁
  exact ⟨by nlinarith only [a,b],by nlinarith only [d,e]⟩

def knActualRadialPathAngularRate (P:Parameters) (r₀ r₁ C s t:ℝ) :=
  C*horizonShift P (knActualRadialPathRadius r₀ r₁ (knActualRadialPathCut t)) s

theorem kn_actual_radial_path_angular_rate_continuous
    (P:Parameters) (r₀ r₁ C s:ℝ) (L:outer P<min r₀ r₁) (s0:0≤s) (s1:s≤1) :
    Continuous (knActualRadialPathAngularRate P r₀ r₁ C s) := by
  let X := fun t=>knActualRadialPathRadius r₀ r₁ (knActualRadialPathCut t)
  have Xc : Continuous X := by unfold X knActualRadialPathRadius knActualRadialPathCut;fun_prop
  have N (t:ℝ) : azimuthB P (X t) s≠0 := by
    have gt := L.trans_le (kn_actual_radial_path_radius_in_Icc r₀ r₁ _
      (kn_actual_radial_path_cut_in_Icc t)).1
    have A := kn_original_bl_exterior_positivity_and_radial_cap P _ s gt s0 s1
    exact ((pow_pos A.1 4).trans_le A.2.2.2.1).ne'
  have A : Continuous fun t=>radialA P (X t) := by unfold radialA;fun_prop
  have D : Continuous fun t=>radialDelta P (X t) := by unfold radialDelta;fun_prop
  have B : Continuous fun t=>azimuthB P (X t) s := by unfold azimuthB;fun_prop
  exact continuous_const.mul ((continuous_const.mul (A.sub D)).div B N)

theorem kn_actual_radial_path_phase_exists
    (P:Parameters) (r₀ r₁ C s:ℝ) (L:outer P<min r₀ r₁) (s0:0≤s) (s1:s≤1) :
    ∃θ:ℝ→ℝ,Continuous θ ∧ θ 0=0 ∧ ∀t∈Icc (0:ℝ) 1,
      HasDerivAt θ (C*horizonShift P (knActualRadialPathRadius r₀ r₁ t) s) t := by
  let W := knActualRadialPathAngularRate P r₀ r₁ C s
  have JW := kn_actual_radial_path_angular_rate_continuous P r₀ r₁ C s L s0 s1
  let θ := fun t=>∫ z in 0..t,W z
  have θd (t:ℝ) : HasDerivAt θ (W t) t :=
    intervalIntegral.integral_hasDerivAt_right (JW.intervalIntegrable 0 t)
      (JW.continuousOn.stronglyMeasurableAtFilter isOpen_univ t (by simp)) JW.continuousAt
  refine ⟨θ,continuous_iff_continuousAt.mpr (fun t=>(θd t).continuousAt),?_,?_⟩
  · exact intervalIntegral.integral_same
  · intro t ht
    simpa only [W,knActualRadialPathAngularRate,kn_actual_radial_path_cut_eq ht] using θd t

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_radial_path_angular_rate_continuous
#print axioms EMClassification.KNConverse.kn_actual_radial_path_phase_exists
