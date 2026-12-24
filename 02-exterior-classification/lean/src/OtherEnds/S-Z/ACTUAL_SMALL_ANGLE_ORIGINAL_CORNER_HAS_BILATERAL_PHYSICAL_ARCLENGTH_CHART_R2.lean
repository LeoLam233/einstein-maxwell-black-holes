import TOD6_OTHER_END_ACTUAL_PHYSICAL_SMALL_GAP_CORNER_ROOM_HAS_IMMERSED_NATIVE_CURVE_R2
import TOD6_OTHER_END_ACTUAL_MOVING_NATIVE_METRIC_HAS_A_UNIT_ARCLENGTH_ROOM_R3
import TOD6_OTHER_END_ACTUAL_NATIVE_REGULAR_REAL_CURVE_SPEED_IS_SMOOTH_AND_POSITIVE_R2
import TOD6_OTHER_END_ACTUAL_POSITIVE_PHYSICAL_CLOCK_HAS_TWO_SIDED_LOCAL_READBACK
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- A small-gap genuine far corner has its own two-sided actual arclength
chart, not just a unit vector at the basepoint. The velocity is exactly
unit for the moving original spacetime metric pulled back to the same cut. -/
theorem OriginalKIDEndContext.other_end_actual_real_original_corner_has_a_bilateral_unit_speed_chart_of_the_same_zero_set
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R < ‖B.c.x‖ →
      Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w) < 1 →
      ∃ (γ : ℝ → SpaceModel) (clock : SpaceModel → ℝ),
        γ 0=B.c.x ∧ clock B.c.x=0 ∧ ContDiffAt ℝ ∞ γ 0 ∧ ContDiffAt ℝ ∞ clock B.c.x ∧
        (∀ᶠ y in 𝓝 B.c.x, (B.f y=0 ∧ B.g y=0) ↔ γ (clock y)=y) ∧
        ∀ᶠ a in 𝓝 0, clock (γ a)=a ∧ B.f (γ a)=0 ∧ B.g (γ a)=0 ∧
          ∃ v : SpaceModel, HasDerivAt γ v a ∧
            Q.raw.g (Q.selectedEnd.ι (γ a)) (mfderiv CutModel STModel Q.selectedEnd.ι (γ a) v)
              (mfderiv CutModel STModel Q.selectedEnd.ι (γ a) v)=1 := by
  obtain ⟨r₁,hr,hCurve⟩ := Q.other_end_actual_positive_gap_small_corner_room_has_native_immersed_curve
  obtain ⟨r₂,_,hSpeed⟩ := Q.other_end_actual_moving_cut_length_density_smooth_and_positive
  obtain ⟨r₃,_,hB⟩ := Q.other_end_actual_native_block_symm_inv_and_metric_read
  let R := max (max r₁ r₂) r₃
  refine ⟨R,hr.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro x₀ s B hX hSmall
  let x := B.c.x
  have h₁ : r₁ < ‖x‖ := ((le_max_left r₁ r₂).trans (le_max_left _ _)).trans_lt hX
  have h₂ : r₂ < ‖x‖ := ((le_max_right r₁ r₂).trans (le_max_left _ _)).trans_lt hX
  have h₃ : r₃ < ‖x‖ := (le_max_right _ _).trans_lt hX
  obtain ⟨ell,c,hx,hRead,hC,_,hV,hZ,hZ'⟩ := hCurve x₀ s B h₁ hSmall
  let t := ell x
  let A := fun z => otherEndCutBilinearWritten (Q.endMetric z)
  let m := fun u => Real.sqrt (A (c u) (deriv c u) (deriv c u))
  have hRPos : r₂ < ‖c t‖ := by change r₂ < ‖c (ell B.c.x)‖; rw [hx]; exact h₂
  obtain ⟨hS,hP⟩ := hSpeed c t hRPos hC hV
  obtain ⟨F,b,hF0,hb0,hFC,hBC,hDF,hI⟩ :=
    other_end_actual_native_regular_curve_has_moving_metric_unit_arclength_room c A t hC hS hP
  have hbt : Tendsto b (𝓝 0) (𝓝 t) := by
    have h := hBC.continuousAt.tendsto; rw [hb0] at h; exact h
  have hPositive : ∀ᶠ u in 𝓝 t, 0<m u := hS.continuousAt (Ioi_mem_nhds hP)
  have hInv := other_end_actual_positive_clock_and_right_inverse_give_bilateral_local_readback
    F b t hF0 hb0 hBC.continuousAt
    ((hDF.and hPositive).mono (fun u hu => ⟨m u,hu.2,hu.1⟩)) (hI.mono (fun _ hu => hu.1))
  let γ := c ∘ b
  let clock := F ∘ ell
  have hγ0 : γ 0=x := by change c (b 0)=x; rw [hb0]; exact hx
  have hCb : ContDiffAt ℝ ∞ c (b 0) := hb0.symm ▸ hC
  have hγC : ContDiffAt ℝ ∞ γ 0 := hCb.comp 0 hBC
  have hγ : Tendsto γ (𝓝 0) (𝓝 x) := by
    have h := hγC.continuousAt.tendsto; rw [hγ0] at h; exact h
  refine ⟨γ,clock,hγ0,hF0,hγC,hFC.comp x ell.contDiff.contDiffAt,?_,?_⟩
  · filter_upwards [hZ,ell.continuous.continuousAt.tendsto.eventually hInv] with y hy hi
    change (B.f y=0 ∧ B.g y=0) ↔ c (b (F (ell y)))=y
    rw [hi]; exact hy
  · filter_upwards [hI,hbt.eventually hZ',hγ.eventually
      ((isOpen_lt continuous_const continuous_norm).mem_nhds h₃)] with a ha hz hf
    obtain ⟨v,hD,hU⟩ := ha.2.2
    obtain ⟨_,_,_,hMat⟩ := hB (γ a) hf
    have hTrue := (other_end_actual_cut_bilinear_written_reads_matrix (Q.endMetric (γ a)) v v).trans
      ((hMat v v).trans (Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric Q.selectedEnd (γ a) v v))
    refine ⟨?_,hz.1,hz.2,v,hD,hTrue.symm.trans hU⟩
    change F (ell (c (b a)))=a
    rw [hRead]; exact ha.1

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_real_original_corner_has_a_bilateral_unit_speed_chart_of_the_same_zero_set
