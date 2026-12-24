import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_COMMON_LAUNCH_RADIUS_R2
import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import TOD6_HORIZON_GENERATOR_UNIFORM_ANNULUS_EXCLUSION
import GEODESIC_ACTUAL_CHART_CONE_R2

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A fixed local time covector bounds the speed of each genuine
future causal tangent near the terminal event, independently of
how that original path is parametrized. -/
theorem horizon_terminal_local_written_time_dominates_causal
    (G : Cov2) (O : Set SpaceTimeModel) (V : SpaceTimeModel → SpaceTimeModel)
    (C : ChartCone G O V) {x : SpaceTimeModel} (hx : x ∈ O)
    (hO : IsOpen O) (hB : ContinuousAt (chartB G) x) :
    let τ := -((chartB G x).flip (V x))
    ∃ (c : ℝ), 0 < c ∧ ∀ᶠ y in 𝓝 x, ∀ v : SpaceTimeModel,
      ChartCausal G V y v → c*‖v‖ ≤ τ v := by
  let B := chartB G x
  let τ := -(B.flip (V x))
  let S := sphere (0:SpaceTimeModel) 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:SpaceTimeModel) 1)
  let Z : Set (ℝ × S) := {q | B q.2.val q.2.val ≤ q.1 ∧
    B q.2.val (V x) ≤ q.1 ∧ τ q.2.val ≤ q.1}
  have hv : Continuous (fun q : ℝ × S => q.2.val) := continuous_subtype_val.comp continuous_snd
  have hz : IsClosed Z :=
    (isClosed_le ((continuous_const.clm_apply hv).clm_apply hv) continuous_fst).inter
      ((isClosed_le ((B.flip (V x)).continuous.comp hv) continuous_fst).inter
        (isClosed_le (τ.continuous.comp hv) continuous_fst))
  have h0 (v : S) : (0,v) ∉ Z := by
    rintro ⟨hg,hv',ht⟩
    have hunit : ‖v.val‖ = 1 := by simpa only [S,mem_sphere,dist_zero_right] using v.property
    have hn : v.val ≠ 0 := by intro h; simp [h] at hunit
    have hVt : B (V x) (V x) < 0 := C.time x hx
    have hN := C.pair_ne_zero hx hn hg hVt
    have hStr : B v.val (V x) < 0 := lt_of_le_of_ne hv' hN
    have he : τ v.val = -B v.val (V x) := rfl
    exact (not_le_of_gt (show 0 < τ v.val by rw [he]; exact neg_pos.mpr hStr)) ht
  obtain ⟨ε,hε,hNot⟩ := horizonGenerator_uniform_annulus_exclusion Z hz h0
  let c := ε/2
  have hc : 0 < c := half_pos hε
  let bx := fun q : SpaceTimeModel × S => q.1 + x
  let U : Set (SpaceTimeModel × S) :=
    {q | |B q.2.val q.2.val - chartB G (bx q) q.2.val q.2.val| < c ∧
      |B q.2.val (V x) - chartB G (bx q) q.2.val (V (bx q))| < c}
  have hV := C.continuous.continuousAt (hO.mem_nhds hx)
  have hbx (v : S) : ContinuousAt bx (0,v) :=
    continuous_fst.continuousAt.add continuousAt_const
  have h₀ (v : S) : bx (0,v) = x := zero_add x
  have hU (v : S) : ((0:SpaceTimeModel),v) ∈ interior U := by
    rw [mem_interior_iff_mem_nhds]
    have hb' : ContinuousAt (chartB G ∘ bx) (0,v) :=
      hB.comp_of_eq (hbx v) (h₀ v)
    have hv' : ContinuousAt (V ∘ bx) (0,v) :=
      hV.comp_of_eq (hbx v) (h₀ v)
    have hv₂ : Continuous (fun q : SpaceTimeModel × S => q.2.val) := continuous_subtype_val.comp continuous_snd
    have hBc : Continuous (fun _ : SpaceTimeModel × S => B) := continuous_const
    have hb₁ := (show Continuous (fun q : SpaceTimeModel × S => B q.2.val q.2.val) from (hBc.clm_apply hv₂).clm_apply hv₂).continuousAt (x:=(0,v))
    have hb₂ := ((hBc.clm_apply hv₂).clm_apply
      (show Continuous (fun _ : SpaceTimeModel × S => V x) from continuous_const)).continuousAt (x:=(0,v))
    have hF := (hb₁.sub ((hb'.clm_apply hv₂.continuousAt).clm_apply hv₂.continuousAt)).abs
    have hJ := (hb₂.sub ((hb'.clm_apply hv₂.continuousAt).clm_apply hv')).abs
    have Hf : ∀ᶠ q in 𝓝 ((0:SpaceTimeModel),v),
        |B q.2.val q.2.val - chartB G (bx q) q.2.val q.2.val| < c :=
      hF.eventually (Iio_mem_nhds (by simpa only [Function.comp_apply,Pi.sub_apply,h₀,B,sub_self,abs_zero] using hc))
    have Hj : ∀ᶠ q in 𝓝 ((0:SpaceTimeModel),v),
        |B q.2.val (V x) - chartB G (bx q) q.2.val (V (bx q))| < c :=
      hJ.eventually (Iio_mem_nhds (by simpa only [Function.comp_apply,Pi.sub_apply,h₀,B,sub_self,abs_zero] using hc))
    exact Hf.and Hj
  obtain ⟨δ,hδ,hGood⟩ := horizon_generator_compact_frame_common_open_radius (interior U) isOpen_interior hU
  refine ⟨c,hc,?_⟩
  filter_upwards [ball_mem_nhds x hδ] with y hy v hvy
  have hn := norm_ne_zero_iff.mpr hvy.nonzero
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    simp only [w,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ hn]
  have hwB : chartB G y w w ≤ 0 := by
    simp only [w,map_smul,smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos (by positivity) hvy.1)
  have hwD : chartB G y w (V y) ≤ 0 := by
    simp only [w,map_smul,smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hvy.2.le
  let wS : S := ⟨w,by simpa only [S,mem_sphere,dist_zero_right] using hw⟩
  have hbδ : ‖y-x‖ < δ := by simpa only [mem_ball,dist_eq_norm] using hy
  have hClose := interior_subset (hGood (y-x) hbδ wS)
  have hRead : bx (y-x,wS) = y := sub_add_cancel y x
  have he₁ : |B w w-chartB G y w w| < c := by
    have hA := hClose.1
    rw [hRead] at hA
    exact hA
  have he₂ : |B w (V x)-chartB G y w (V y)| < c := by
    have hA := hClose.2
    rw [hRead] at hA
    exact hA
  have hg₁ : B w w ≤ c := by
    linarith only [le_abs_self (B w w-chartB G y w w),he₁,hwB]
  have hg₂ : B w (V x) ≤ c := by
    linarith only [le_abs_self (B w (V x)-chartB G y w (V y)),he₂,hwD]
  have htc : c < τ w := by
    by_contra! h
    exact hNot c (by simpa only [Real.norm_eq_abs,abs_of_pos hc] using half_lt_self hε)
      wS ⟨hg₁,hg₂,h⟩
  have hMul := mul_le_mul_of_nonneg_left htc.le (norm_nonneg v)
  rw [show τ w = ‖v‖⁻¹ * τ v by simp only [w,map_smul,smul_eq_mul],←mul_assoc,
    mul_inv_cancel₀ hn,one_mul] at hMul
  simpa only [mul_comm c] using hMul

end
end EMClassification
#print axioms EMClassification.horizon_terminal_local_written_time_dominates_causal