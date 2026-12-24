import TOD6_OTHER_END_ACTUAL_TRUE_FIRST_SCREEN_SPATIAL_DERIVATIVES_ARE_CONTINUOUS_JOINTLY_OVER_ARBITRARY_TOPOLOGICAL_FRAME_FAMILIES_WITHOUT_DIFFERENTIATING_THE_FRAME_PARAMETER_R3
import TOD6_OTHER_END_ACTUAL_COMPACT_ORIGINAL_RADIAL_SCREEN_CLOCKS_HAVE_A_SINGLE_STRICT_POSITIVE_PHYSICAL_COEFFICIENT_READ_FROM_THE_SAME_TIMELIKE_OBSERVER_R3
import TOD6_OTHER_END_ACTUAL_A_TRUE_PHYSICAL_TWO_SCREEN_GRAM_MATRIX_WITH_QUARTER_CONTROL_HAS_HALF_COERCIVITY_AND_A_STRICT_HALF_AREA_DETERMINANT_R3
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_FIRST_SCREEN_DISK_AT_ZERO_HAS_EXACT_PHYSICAL_DERIVATIVES_EQUAL_TO_ITS_TWO_ORIGINAL_SCREEN_VECTORS_R5
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1600000
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤:ENat):WithTop ENat) M]
  [IsManifold CutModel ((⊤:ENat):WithTop ENat) S]

/-- Uniform positivity of the *actual spatial derivatives* of F₀
on a compact family of native frames. No differentiable structure on
the indexing space and no continuation of the invariant set away from
the central axis is required. -/
theorem ClassificationInput.other_end_actual_compact_original_linear_first_screens_have_a_uniform_positive_native_spatial_plane
    (H:ClassificationInput (M:=M) (S:=S)) {P Q:Type*} [TopologicalSpace P] [CompactSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (b:P→M) (D:P→Q→L[ℝ]SpaceTimeModel) (e₁ e₂:Q)
    (hb:Continuous b) (hD:∀ x:P,ContinuousAt (fun y => (chartForward (b x) (b y)).comp (D y)) x)
    (h₀:∀ x:P,H.g (b x) (D x e₁) (D x e₁)=1 ∧ H.g (b x) (D x e₂) (D x e₂)=1 ∧
      H.g (b x) (D x e₁) (D x e₂)=0) :
    let F:=fun (w:Q) (y:P) => H.actualExpBase (b y,D y w)
    let U:=fun (z:Q×P) (d:Q) => mfderiv 𝓘(ℝ,Q) STModel (fun w => F w z.2) z.1 d
    ∃ ε>0,∀ w:Q,‖w‖<ε → ∀ y:P,let z:Q×P:=(w,y)
      let B:=H.g (F w y)
      1/2<B (U z e₁) (U z e₁)*B (U z e₂) (U z e₂)-(B (U z e₁) (U z e₂))^2 ∧
      ∀ a d:ℝ,(a^2+d^2)/2≤B (a • U z e₁+d • U z e₂) (a • U z e₁+d • U z e₂) ∧
        B (a • U z e₁+d • U z e₂) (a • U z e₁+d • U z e₂)≤2*(a^2+d^2) := by
  dsimp only
  let F:=fun (w:Q) (y:P) => H.actualExpBase (b y,D y w)
  let R:=fun z:Q×P => F z.1 z.2
  let U:=fun (d:Q) (z:Q×P) => mfderiv 𝓘(ℝ,Q) STModel (fun w => F w z.2) z.1 d
  let C:=fun (v u:Q) (z:Q×P) => H.g (R z) (U v z) (U u z)
  let W:Set (Q×P):={z | C e₁ e₁ z∈Ioo ((3:ℝ)/4) (5/4) ∧ C e₂ e₂ z∈Ioo ((3:ℝ)/4) (5/4) ∧
    C e₁ e₂ z∈Ioo (-(1:ℝ)/4) (1/4)}
  have hInt (x:P) : ((0:Q),x)∈interior W := by
    let p:=b x
    let e:=extChartAt STModel p
    let z:Q×P:=(0,x)
    have hp : b x∈e.source := mem_extChartAt_source p
    obtain ⟨A⟩ := actualChartIVP_exists H.g H.g_smooth H.lorentz p e.target
      (isOpen_extChartAt_target p) (Subset.refl _) (e (b x)) (e.map_source hp)
    have hA : phaseIn p (b x,D x 0)∈A.domain := by
      change (e (b x),chartForward p (b x) (D x 0))∈A.domain
      have hv : chartForward p (b x) (D x 0)=(0:SpaceTimeModel) :=
        (congrArg (chartForward p (b x)) (D x).map_zero).trans (chartForward p (b x)).map_zero
      exact (congrArg (fun v:SpaceTimeModel => (e (b x),v)∈A.domain) hv).mpr A.domain_mem
    obtain ⟨hR,hU⟩ := H.other_end_actual_screen_spatial_mfderivatives_are_continuous_over_an_arbitrary_native_topological_frame_family
      b D x 0 p hp hb.continuousAt (hD x) A hA
    obtain ⟨hF₀,_,hU₀⟩ := H.other_end_actual_linear_original_screen_exponential_at_zero_has_its_full_untwisted_physical_mfderivative
      p (D x)
    have hR₀ : R z=p := hF₀
    have hsrc : R z∈e.source := hR₀.symm ▸ hp
    have hU₀' (v:Q) : U v z=D x v := hU₀ v
    have hC (v u:Q) : ContinuousAt (C v u) z :=
      H.other_end_actual_pairing_of_two_moving_native_vectors_is_continuous_in_one_actual_chart
        R (U v) (U u) z p hsrc hR (hU v) (hU u)
    have hC₀ (v u:Q) : C v u z=H.g p (D x v) (D x u) := by
      change H.g (R z) (U v z) (U u z)=_
      rw [hU₀' v,hU₀' u,hR₀]
    have h11 : C e₁ e₁ z=1 := (hC₀ _ _).trans (h₀ x).1
    have h22 : C e₂ e₂ z=1 := (hC₀ _ _).trans (h₀ x).2.1
    have h12 : C e₁ e₂ z=0 := (hC₀ _ _).trans (h₀ x).2.2
    have h₁ : ∀ᶠ q in 𝓝 z,C e₁ e₁ q∈Ioo ((3:ℝ)/4) (5/4) :=
      (hC e₁ e₁).preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [h11];constructor <;> norm_num))
    have h₂ : ∀ᶠ q in 𝓝 z,C e₂ e₂ q∈Ioo ((3:ℝ)/4) (5/4) :=
      (hC e₂ e₂).preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [h22];constructor <;> norm_num))
    have h₃ : ∀ᶠ q in 𝓝 z,C e₁ e₂ q∈Ioo (-(1:ℝ)/4) (1/4) :=
      (hC e₁ e₂).preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [h12];constructor <;> norm_num))
    exact mem_interior_iff_mem_nhds.mpr (h₁.and (h₂.and h₃))
  obtain ⟨ε,hε,h⟩ := horizon_generator_compact_frame_common_open_radius (interior W) isOpen_interior hInt
  refine ⟨ε,hε,?_⟩
  intro w hw y
  let z:Q×P:=(w,y)
  have hInc : interior W ⊆ W := interior_subset
  have hh : (w,y)∈W := hInc (h w hw y)
  exact other_end_actual_near_unit_native_screen_gram_controls_every_direction_and_its_area
    (H.g (R z)) (U e₁ z) (U e₂ z) (actualMetric_symmetry H.g H.lorentz (R z) _ _) hh.1 hh.2.1 hh.2.2

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_compact_original_linear_first_screens_have_a_uniform_positive_native_spatial_plane
