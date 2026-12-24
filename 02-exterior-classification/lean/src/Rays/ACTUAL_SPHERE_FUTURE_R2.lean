import RAY_ACTUAL_NORMAL_START_R3
import GEODESIC_ACTUAL_NORMAL_BARRIER_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)} {R : ℝ}

theorem GoodSphere.state_future (hs : H.GoodSphere R) (a : ActualEndUnitSphere) (t : ℝ) :
    FutureCausal H.g H.timeDirection (H.sphereState t R a).1 (H.sphereState t R a).2 := by
  let u := R • a.val
  let x := H.tailSweep (t,u)
  let B : ChartBilinear := H.g x
  let n : SpaceTimeModel := H.tubeN (t,u)
  let V : SpaceTimeModel := H.timeDirection x
  let J := H.tailSpatial t u
  let N := sphereNu B J a
  let path : ℝ → SpaceTimeModel := fun r => n + r • N
  have hu := hs.far.trans_eq (H.actualSphereRadius_eq hs.far a).symm
  have hn : FutureTimelike H.g H.timeDirection x n := by
    have hf := H.selectedEnd.normal_actual _ (H.beyond_original_radius.trans hu)
    exact H.stationary_futureTimelike t _ _ hf.2.1
  have F : ActualSpacelikeFrame B J n := hs.translated_frame a t x rfl
  have hv : B n N = 0 := by
    unfold N sphereNu
    rw [map_smul,F.normal,smul_zero]
  have h₀ (r : ℝ) : B (path r) n = -1 := by
    simp only [path,map_add,add_apply,map_smul,smul_apply,F.unit,F.symm N n,hv,smul_zero,add_zero]
  have hN : B N N = 1 := F.nu_unit a
  have hNpair (r : ℝ) : B (path r) N = r := by
    simp only [path,map_add,add_apply,map_smul,smul_apply,hv,hN,zero_add,smul_eq_mul,mul_one]
  have hsq (r : ℝ) : B (path r) (path r) = -1 + r^2 := by
    calc
      B (path r) (path r) = B (path r) n + r * B (path r) N := by
        change B (path r) (n+r • N) = _
        rw [map_add,map_smul,smul_eq_mul]
      _ = -1 + r^2 := by rw [h₀,hNpair,pow_two]
  have hpath : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have hpair : Continuous (fun r => B (path r) V) :=
    (B.continuous.comp hpath).clm_apply continuous_const
  have hpos (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : B (path r) V ≠ 0 := by
    intro he
    have hne : path r ≠ 0 := by
      intro h
      have hx := h₀ r
      rw [h,map_zero,zero_apply] at hx
      norm_num at hx
    have hcaus : B (path r) (path r) ≤ 0 := by
      rw [hsq,pow_two]
      nlinarith only [mul_le_mul_of_nonneg_left hr.2 hr.1,hr.2]
    have hb := actualLorentz_causalPerp_nonnegative H.g H.lorentz x (path r) V hne hcaus he
    exact (not_lt_of_ge hb) (H.timelike_direction x)
  have hneg0 : B (path 0) V < 0 := by
    have hnv : B n V < 0 := hn.2
    simpa only [path,zero_smul,add_zero] using hnv
  have hneg1 := actual_interval_sign hpair.continuousOn hpos
    (show (0:ℝ) ∈ Icc 0 1 by simp) hneg0 1 (by simp)
  refine ⟨(hs.state_null a t).le,?_⟩
  change B (n + N) V < 0
  simpa only [path,one_smul] using hneg1

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.GoodSphere.state_future
