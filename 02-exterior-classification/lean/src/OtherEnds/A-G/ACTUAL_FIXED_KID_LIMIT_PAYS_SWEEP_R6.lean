import TOD6_OTHER_END_ACTUAL_NATIVE_ADM_PLANE_POSITIVITY_R4
import TOD6_OTHER_END_ACTUAL_UNIFORM_RADIAL_PRICE_TO_TENDSTO
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2
import TOD2_ANY_END_KID_ACTUAL_NATIVE_LAPSE_SHIFT_UNIFORM_LIMIT_R4
import TOD2_ANY_END_KID_TRUE_FIXED_COVECTOR_RAISE_R4
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace OriginalKIDEndContext

set_option maxHeartbeats 800000 in
theorem other_end_actual_fixed_covector_from_translation_pays_uniform_far_sweep
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (Tlim : Ix4 → ℝ) (R C : ℝ) (hC : 0 < C)
    (hRate : ∀ x : SpaceModel, R ≤ ‖x‖ → ‖Q.normOriginalKIDValueVec x-Tlim‖ ≤
      C*‖x‖^(-Q.selectedEnd.exponent))
    (v : SpaceModel) (hv : v ≠ 0)
    (hMargin : |(-Tlim 0)| * ‖v‖ < inner ℝ (WithLp.toLp 2 (fun i : Ix3 => Tlim i.succ)) v) :
    ∃ R₁ ≥ Q.selectedEnd.R₀, ∀ (p : Q.raw.outside) (u : SpaceModel), R₁ < ‖u‖ →
      Q.selectedEnd.ι u = p.val →
      let P := innerSL ℝ v
      let W := fun z : ℝ × P.ker => Q.raw.actualFlowboxWritten p
        (z.1, extChartAt STModel p.val (Q.selectedEnd.ι (u+z.2.val)))
      ∀ w ≠ 0, 0 < Q.raw.g p.val (fderiv ℝ W (0,0) w) (fderiv ℝ W (0,0) w) := by
  let E := Q.selectedEnd
  let N := Q.actualOriginalEndLapse
  let Y := Q.actualOriginalEndRaisedShift
  let z := WithLp.toLp 2 (fun i : Ix3 => Tlim i.succ)
  let D := Q.actualOriginalEndRaiseFixedCovector v
  let F := comap (fun x : SpaceModel => ‖x‖) atTop
  obtain ⟨r,_,K,_,hK⟩ := Q.actual_original_raised_lapse_shift_limits_uniformly_on_same_far_end Tlim R C hC hRate
  obtain ⟨rd,_,K₁,_,hD⟩ := Q.actual_original_fixed_covector_raise_reads_all_physical_legs v
  obtain ⟨rs,_,hS⟩ := Q.actual_original_same_far_Killing_normal_and_raised_tangent_split
  obtain ⟨rp,hrp,hP⟩ := Q.raw.other_end_arbitrary_metricFloor E
  have hn : Tendsto N F (𝓝 (-Tlim 0)) :=
    other_end_actual_uniform_radial_price_to_tendsto N (-Tlim 0) E.exponent K r E.af.1 (by
      intro u hu
      rw [Real.norm_eq_abs]
      exact (le_add_of_nonneg_right (norm_nonneg (Y u-z))).trans (hK u hu.le))
  have hy : Tendsto Y F (𝓝 z) :=
    other_end_actual_uniform_radial_price_to_tendsto Y z E.exponent K r E.af.1 (by
      intro u hu
      exact (le_add_of_nonneg_left (abs_nonneg (N u-(-Tlim 0)))).trans (hK u hu.le))
  have hd : Tendsto D F (𝓝 v) :=
    other_end_actual_uniform_radial_price_to_tendsto D v E.exponent K₁ rd E.af.1
      (fun u hu => (hD u hu).2)
  have hM := other_end_actual_fixed_plane_normal_margin_from_native_limits F N Y D (-Tlim 0) z v hn hy hd hMargin
  rw [Filter.eventually_comap] at hM
  obtain ⟨rm,hrm⟩ := eventually_atTop.1 hM
  refine ⟨max rp (max rd (max rs rm)),hrp.trans (le_max_left _ _),?_⟩
  intro p u hu he
  have hPr := (le_max_left rp _).trans_lt hu
  have hDr := ((le_max_left rd _).trans (le_max_right rp _)).trans_lt hu
  have hSr := ((le_max_left rs _).trans ((le_max_right rd _).trans (le_max_right rp _))).trans_lt hu
  have hMr := ((le_max_right rs rm).trans ((le_max_right rd _).trans (le_max_right rp _))).trans_lt hu
  exact Q.raw.other_end_actual_native_ADM_margin_pays_positive_plane_sweep E p u (hrp.trans_lt hPr) he
    (N u) (Y u) v (D u) hv (hS u hSr).2
    (fun (w : SpaceModel) hw => by
      have hw' : w ≠ (0 : SpaceModel) := hw
      have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw'
      exact (show (0:ℝ) < (1/2)*‖w‖^2 by positivity).trans_le (hP u hPr w))
    (fun w => by
      rw [actualMetric_symmetry Q.raw.g Q.raw.lorentz (E.ι u)]
      simpa [PiLp.inner_apply,mul_comm] using (hD u hDr).1 w)
    (hrm _ hMr.le u rfl)

end OriginalKIDEndContext
end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_fixed_covector_from_translation_pays_uniform_far_sweep
