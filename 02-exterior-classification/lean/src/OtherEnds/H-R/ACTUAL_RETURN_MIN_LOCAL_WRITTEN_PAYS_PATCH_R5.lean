import TOD6_OTHER_END_ACTUAL_RETURN_MIN_TWO_LEGS_ALIGN_R4

import TOD6_OTHER_END_ACTUAL_TRUE_LEG_SAME_FUTURE_NORMAL_PAIR_R4

import TOD6_OTHER_END_ACTUAL_ALL_SWEEP_TANGENTS_PATCH_JETS
import GEODESIC_ACTUAL_AF_SPHERE_COEFFICIENT_R2
import TOD6_OTHER_END_ACTUAL_SWEPT_CUT_PROJECTION_FROM_SPD
import TOD6_OTHER_END_ACTUAL_SWEPT_CUT_NORMAL_FROM_PROJECTION_R2
import TOD6_OTHER_END_ACTUAL_TRANSVERSE_HEIGHT_OPEN_CONTINUITY
import TOD6_OTHER_END_ACTUAL_EXTEND_WRITTEN_ZERO_GERM_R4

import TOD6_OTHER_END_ACTUAL_PATCH_GEOMETRY_FROM_SAME_GERM_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S E : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside}

set_option maxHeartbeats 1000000 in
/-- At the return minimum, the original locally written strictly
spacelike sweep pays both missing ingredients: the null legs align
when tested against real sweep tangents, and one signed defining
height gives the true straddling geometry in their two charts. -/
theorem other_end_actual_return_minimum_local_written_sweep_pays_aligned_patch
    (x : SpaceModel) (hx : H.R < ‖x‖) (B₀ : Set H.outside)
    (hB₀ : IsCompact B₀) (hne : B₀.Nonempty) (hTail : ∀ q ∈ B₀, q.val ∈ endTail H.selectedEnd.ι H.R)
    (K : Set H.outside) (p : H.outside)
    (hMin : ∀ q ∈ K, H.otherEndActualForwardArrival B₀ p + H.otherEndActualBackwardArrival B₀ p ≤
      H.otherEndActualForwardArrival B₀ q + H.otherEndActualBackwardArrival B₀ q)
    {a q b : actualPathClassCover o} (L : H.NormalLeg o a q) (R : H.NormalLeg o q b)
    (hl : L.world = 0) (hr : R.world = 0)
    (A₀ A₁ : H.outside) (hA₀ : A₀ ∈ B₀) (hA₁ : A₁ ∈ B₀)
    (h0 : CausalReach H.g H.timeDirection
      (H.flow.eval (-(H.otherEndActualBackwardArrival B₀ p)) A₀.val) (H.coverPoint o a))
    (h1 : CausalReach H.g H.timeDirection (H.coverPoint o b)
      (H.flow.eval (H.otherEndActualForwardArrival B₀ p) A₁.val))
    (c : E → SpaceTimeModel) (z : E) (hc : ContDiffAt ℝ ∞ c z)
    (hDim : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ SpaceTimeModel)
    (hC₀ : c z = extChartAt STModel (H.coverPoint o q) (H.coverPoint o q))
    (hPos : ∀ w ≠ 0, 0 < H.g (H.coverPoint o q) (fderiv ℝ c z w) (fderiv ℝ c z w))
    (hReg : ∀ᶠ y in 𝓝 z, ∃ d ∈ K, ∃ t : ℝ,
      (extChartAt STModel (H.coverPoint o q)).symm (c y) = H.flow.eval t d.val) :
    ∃ (P : Set (actualPathClassCover o)) (s : ℝ),
      0 < s ∧ R.k0 = s • L.k1 ∧ Nonempty (OtherEndMarkedPatchGeometry L R P) ∧
      ∀ y ∈ P, ∃ d ∈ K, ∃ t : ℝ, H.coverPoint o y = H.flow.eval t d.val := by
  let p₀ := H.coverPoint o q
  let P : Set (actualPathClassCover o) :=
    {y | ∃ d ∈ K, ∃ t : ℝ, H.coverPoint o y = H.flow.eval t d.val}
  let D := fderiv ℝ c z
  let B : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel →ₗ[ℝ] ℝ := {
    toFun := fun v => (H.g p₀ v).toLinearMap
    map_add' := by
      intro v w
      apply LinearMap.ext
      intro u
      exact congrArg (fun A : SpaceTimeModel →L[ℝ] ℝ => A u) (map_add (H.g p₀) v w)
    map_smul' := by
      intro s v
      apply LinearMap.ext
      intro u
      exact congrArg (fun A : SpaceTimeModel →L[ℝ] ℝ => A u) (map_smul (H.g p₀) s v) }
  have hSym : ∀ u v, B u v = B v u := actualMetric_symmetry H.g H.lorentz p₀
  have hInj : Injective D := by
    intro u v hEq
    by_contra hne
    have hp := hPos (u-v) (sub_ne_zero.mpr hne)
    change 0 < B (D (u-v)) (D (u-v)) at hp
    rw [map_sub,hEq,sub_self,map_zero] at hp
    exact (lt_irrefl 0) hp
  let T := H.timeDirection p₀
  obtain ⟨w,hw⟩ := other_end_actual_spacelike_sweep_tangent_projection B D.toLinearMap hPos T
  obtain ⟨n,hn,hNT,hOrth⟩ := other_end_actual_unit_future_normal_from_spacelike_tangent_projection
    B D.toLinearMap hSym hPos T (H.timelike_direction p₀) w hw
  have hN : FutureTimelike H.g H.timeDirection p₀ n :=
    ⟨by change B n n < 0; rw [hn]; norm_num,hNT⟩
  obtain ⟨hNL,hNR⟩ := other_end_actual_adjacent_true_legs_pair_negatively_with_same_future_normal L R n hN
  have hJet (w : E) : ∃ b : ℝ → actualPathClassCover o, H.CoverJet o q (D w) b ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ d ∈ K, ∃ s : ℝ, H.coverPoint o (b t) = H.flow.eval s d.val := by
    have hb : chartBackward p₀ p₀ (D w) = D w := by
      have h := chartBackward_forward p₀ p₀ (mem_extChartAt_source p₀) (D w)
      exact (congrArg (chartBackward p₀ p₀) (center_forward p₀ (show TVec p₀ from D w))).symm.trans h
    obtain ⟨j,hj,hj'⟩ := other_end_actual_all_sweep_tangents_produce_same_patch_jets
      L.D L.dst K p₀ c z hc (mem_extChartAt_source p₀) hC₀ hReg w
    rw [show fderiv ℝ c z w = D w from rfl,hb] at hj
    exact ⟨j,hj,hj'⟩
  obtain ⟨s,hs,hS⟩ := other_end_actual_return_minimum_two_true_legs_align x hx B₀ hB₀ hne hTail
    K p hMin L R hl hr A₀ A₁ hA₀ hA₁ h0 h1 D hInj hDim hPos n hn hOrth hNL hNR hJet
  have hTrans (w : E) (he : D w = L.k1) : False := by
    have hnz : L.k1 ≠ 0 := by
      intro h
      have ht := L.k1_causal.2
      rw [h,map_zero,zero_apply] at ht
      exact (lt_irrefl 0) ht
    have hW : w ≠ 0 := by
      intro hh
      apply hnz
      change (show SpaceTimeModel from L.k1) = 0
      rw [hh,map_zero] at he
      exact he.symm
    have h := hPos w hW
    change 0 < H.g p₀ (D w) (D w) at h
    have hEq : H.g p₀ (D w) (D w) = L.world :=
      (congrArg (fun k : SpaceTimeModel => H.g p₀ k k) he).trans L.k1_sq
    exact (ne_of_gt h) (hEq.trans hl)
  obtain ⟨ρ,h00,hρ,hSlope,⟨U,hU,hU₀,hCont⟩,_,hRange⟩ :=
    other_end_actual_transverse_immersion_produces_cut_height_and_open_continuity
      c z hc L.k1 hInj hTrans hDim
  obtain ⟨f,hf,hEq,hZeros⟩ := H.other_end_actual_extend_written_height_keeps_original_stationary_zero_germ
    p₀ K c z hC₀ ρ U hU hU₀ hCont hRange hReg
  have h1L : fderiv ℝ ρ (extChartAt STModel p₀ p₀) L.k1 = 1 := hC₀ ▸ hSlope
  have h1R : fderiv ℝ ρ (extChartAt STModel p₀ p₀) R.k0 = s := by
    have eS : (show SpaceTimeModel from R.k0) = s • (show SpaceTimeModel from L.k1) := hS
    change fderiv ℝ ρ (extChartAt STModel p₀ p₀) (show SpaceTimeModel from R.k0) = s
    rw [eS,map_smul,h1L,smul_eq_mul,mul_one]
  have hP := other_end_actual_patch_geometry_from_same_signed_physical_germ
    L R K f hf ρ (hC₀ ▸ hρ.differentiableAt (by simp)) (hC₀ ▸ h00)
    hEq hZeros (h1L.symm ▸ zero_lt_one) (h1R.symm ▸ hs)
  exact ⟨P,s,hs,hS,hP,fun _ h => h⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_return_minimum_local_written_sweep_pays_aligned_patch
