import TOD6_OTHER_END_ACTUAL_A_REAL_SPACELIKE_CUT_CROSSED_WITH_POSITIVE_NORMAL_SPEED_ON_ONE_SHEET_HAS_A_SMOOTH_ACTUAL_ROOT_WHOSE_SIGN_IS_EXACTLY_OPPOSITE_TO_THE_CUT_READING_AT_THE_COMMON_CORNER_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem two_actual_outward_sheet_parametrizations_with_one_common_corner_and_one_physical_spacelike_cut_select_their_admissible_intersection_by_the_same_cut_value_and_switch_only_at_the_true_shared_lip
    {Z E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p:E) (A B:E×ℝ→Z) (J:E→Z) (q:Z→ℝ)
    (same:∀ᶠ y in 𝓝 p,A (y,0)=J y ∧ B (y,0)=J y) (base:q (J p)=0)
    (ac:ContDiffAt ℝ ∞ (q ∘ A) (p,0)) (bc:ContDiffAt ℝ ∞ (q ∘ B) (p,0))
    (up:0<fderiv ℝ (q ∘ A) (p,0) (0,1)) (down:fderiv ℝ (q ∘ B) (p,0) (0,1)<0):
    ∃a b:E→ℝ,a p=0 ∧ b p=0 ∧ ContDiffAt ℝ ∞ a p ∧ ContDiffAt ℝ ∞ b p ∧
      (∀ᶠ h in 𝓝 (p,(0:ℝ)),(q (A h)=0 ↔ h.2=a h.1) ∧ (q (B h)=0 ↔ h.2=b h.1)) ∧
      ∀ᶠ y in 𝓝 p,q (A (y,a y))=0 ∧ q (B (y,b y))=0 ∧
        (0≤a y ↔ q (J y)≤0) ∧ (0≤b y ↔ 0≤q (J y)) ∧
        (0≤a y ∨ 0≤b y) ∧
        (0≤a y ∧ 0≤b y → a y=0 ∧ b y=0 ∧ A (y,a y)=J y ∧ B (y,b y)=J y):=by
  let f:=q ∘ A
  let g:=q ∘ B
  let g':=fun x:E×ℝ=> -g x
  have principal:=same.self_of_nhds
  have f0:f (p,0)=0:=(congrArg q principal.1).trans base
  have g0:g' (p,0)=0:=by change -q (B (p,0))=0;rw [principal.2,base,neg_zero]
  have j:HasFDerivAt g' (-(fderiv ℝ g (p,0))) (p,0):=(bc.differentiableAt (by simp)).hasFDerivAt.neg
  have other:0<fderiv ℝ g' (p,0) (0,1):=by rw [j.fderiv,neg_apply];exact neg_pos.mpr down
  obtain ⟨a,ap,as',ar,au⟩:=a_genuine_smooth_cut_reading_with_positive_axial_derivative_has_a_smooth_root_and_its_start_value_has_the_exact_opposite_sign_on_the_whole_nearby_label_germ f p ac f0 up
  obtain ⟨b,bp,bs,br,bu⟩:=a_genuine_smooth_cut_reading_with_positive_axial_derivative_has_a_smooth_root_and_its_start_value_has_the_exact_opposite_sign_on_the_whole_nearby_label_germ g' p bc.neg g0 other
  refine ⟨a,b,ap,bp,as',bs,?_,?_⟩
  · filter_upwards [ar,br] with h hv hk
    exact ⟨hv,by simpa only [g',g,Function.comp_def,neg_eq_zero] using hk⟩
  · filter_upwards [same,au,bu] with y yr av bv
    have s1:f (y,0)=q (J y):=congrArg q yr.1
    have s2:g' (y,0)= -q (J y):=congrArg (fun z:Z=> -q z) yr.2
    have aC:0≤a y ↔ q (J y)≤0:=s1 ▸ av.2.1
    have bC:0≤b y ↔ 0≤q (J y):=by simpa only [s2,neg_nonpos] using bv.2.1
    have bg:q (B (y,b y))=0:=neg_eq_zero.mp bv.1
    refine ⟨av.1,bg,aC,bC,(le_total (q (J y)) 0).imp aC.mpr bC.mpr,?_⟩
    rintro ⟨aa,bb⟩
    have pin:q (J y)=0:=le_antisymm (aC.mp aa) (bC.mp bb)
    have za:a y=0:=av.2.2.mpr (s1.trans pin)
    have zb:b y=0:=bv.2.2.mpr (s2.trans (by rw [pin,neg_zero]))
    exact ⟨za,zb,(congrArg (fun t=>A (y,t)) za).trans yr.1,(congrArg (fun t=>B (y,t)) zb).trans yr.2⟩
end
end EMClassification
#print axioms EMClassification.two_actual_outward_sheet_parametrizations_with_one_common_corner_and_one_physical_spacelike_cut_select_their_admissible_intersection_by_the_same_cut_value_and_switch_only_at_the_true_shared_lip
