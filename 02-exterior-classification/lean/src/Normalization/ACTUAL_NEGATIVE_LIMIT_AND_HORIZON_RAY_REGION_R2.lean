import TOD2_NORM_ACTUAL_EVENTUAL_STRICT_TIMELIKE_FROM_STOKES_R7
import NULL_AREA_RAY_REGION_EVENTUALLY_OPEN

/-! C30R §2–3: actual g(T,T) at the selected end tends
to a strictly negative real number. The actual O₂ limit,
proved without assuming time-like orientation, is combined
with the unconditional original null-exclusion margin. -/
namespace EMClassification
open Set Filter Function
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_stationary_square_has_strict_negative_limit
    (H:ClassificationInput (M:=M) (S:=S)) :
    ∃a<0,Tendsto (fun x:E=>H.g (H.selectedEnd.ι x) (H.T (H.selectedEnd.ι x)) (H.T (H.selectedEnd.ι x)))
      (comap (fun x:E=>‖x‖) atTop) (𝓝 a) := by
  obtain ⟨R,_,C,c0,p,_,_,A⟩ := H.norm_original_Killing_full_same_limit_O2
  have vals (x:E) (hx:R+1≤‖x‖) :
      ‖H.normOriginalGlobalKillingRows x‖≤C ∧
      ‖H.normOriginalGlobalKillingRows x-p‖≤C*‖x‖^(-H.selectedEnd.exponent:ℝ) := by
    have xR : R<‖x‖ := by linarith only [hx]
    have c : 0≤C*‖x‖^(-H.selectedEnd.exponent:ℝ) :=
      mul_nonneg c0.le (Real.rpow_nonneg (norm_nonneg _) _)
    refine ⟨(pi_norm_le_iff_of_nonneg c0.le).mpr ?_,(pi_norm_le_iff_of_nonneg c).mpr ?_⟩
    · intro i
      simpa only [Real.norm_eq_abs] using ((A x xR).1 i).1
    · intro i
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using ((A x xR).1 i).2
  obtain ⟨R₀,_,K,k,price⟩ := H.norm_original_actual_stationary_square_rate p (R+1) C c0 vals
  obtain ⟨δ,d,R₁,neg⟩ := H.norm_original_stationary_field_uniformly_timelike_near_actual_end
  let a := -(p 0)^2+∑i:Ix3,(p i.succ)^2
  have small : Tendsto (fun r:ℝ=>K*r^(-H.selectedEnd.exponent:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop H.selectedEnd.af.1).const_mul K
  obtain ⟨B,b⟩ := eventually_atTop.mp (small.eventually (Iio_mem_nhds (half_pos d)))
  let r := max (max R₀ R₁) (max B 0)+1
  have rR₀ : R₀<r := by
    have q := (le_max_left R₀ R₁).trans (le_max_left (max R₀ R₁) (max B 0))
    unfold r
    linarith only [q]
  have rR₁ : R₁≤r := by
    have q := (le_max_right R₀ R₁).trans (le_max_left (max R₀ R₁) (max B 0))
    unfold r
    linarith only [q]
  have rB : B≤r := by
    have q := (le_max_left B 0).trans (le_max_right (max R₀ R₁) (max B 0))
    unfold r
    linarith only [q]
  have r0 : 0≤r := by
    have q := (le_max_right B 0).trans (le_max_right (max R₀ R₁) (max B 0))
    unfold r
    linarith only [q]
  let y := r • endUnitAxis (0:Ix3)
  have Y : ‖y‖=r := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg r0,norm_original_cartesian_axis_has_unit_norm,mul_one]
  have N : H.normOriginalActualStationarySquare y≤ -δ := neg y (Y.symm ▸ rR₁)
  have error_at_y : |H.normOriginalActualStationarySquare y-a|≤K*r^(-H.selectedEnd.exponent:ℝ) := by
    have q := price y (Y.symm ▸ rR₀)
    rw [Y] at q
    exact q
  have a0 : a<0 := by
    have l := (abs_le.mp error_at_y).1
    have g : K*r^(-H.selectedEnd.exponent:ℝ)<δ/2 := b r rB
    linarith only [l,N,g,d]
  refine ⟨a,a0,?_⟩
  let F := comap (fun x:E=>‖x‖) atTop
  have pr : Tendsto (fun x:E=>‖x‖) F atTop := Filter.map_comap_le
  have err : Tendsto (fun x:E=>‖H.normOriginalActualStationarySquare x-a‖) F (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ (small.comp pr)
    exact (pr.eventually (eventually_gt_atTop R₀)).mono (fun x hx=>by
      change ‖H.normOriginalActualStationarySquare x-a‖≤K*‖x‖^(-H.selectedEnd.exponent:ℝ)
      rw [Real.norm_eq_abs]
      exact price x hx)
  have z : Tendsto (fun x:E=>H.normOriginalActualStationarySquare x-a) F (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr err
  have c : Tendsto (fun _ : E=>a) F (𝓝 a) := tendsto_const_nhds
  simpa only [sub_add_cancel,zero_add,ClassificationInput.normOriginalActualStationarySquare] using z.add c

theorem ClassificationInput.norm_actual_GoodSphere_and_rayRegion_eventually_from_original_end
    (H:ClassificationInput (M:=M) (S:=S)) :
    ∀ᶠ R:ℝ in atTop,H.GoodSphere R ∧ IsOpen (H.rayRegion R) :=
  H.goodSphere_and_rayRegion_open_eventually_of_initial_margin
    H.norm_original_stationary_field_uniformly_timelike_near_actual_end

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_stationary_square_has_strict_negative_limit
#print axioms EMClassification.ClassificationInput.norm_actual_GoodSphere_and_rayRegion_eventually_from_original_end
