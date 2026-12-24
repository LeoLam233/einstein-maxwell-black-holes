import C30RTod5OriginalThreeComponentMaxwellPricesCloseUnderTheirLiteralWeightedProductsAndCrossesR2

namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.RestHarmonic Tod3.PairedGeometry
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceModel
local notation "SS" => C30RTod5TrueWeightedScalar
local notation "O" => restActualExteriorOpen

private theorem original_word_congr_open (f g:E→ℝ)(U:Set E)(uo:IsOpen U)(eq:EqOn f g U)(w:List Ix3):
    EqOn (restTrueCartesianIterated w f) (restTrueCartesianIterated w g) U:=by
  induction w with
  | nil=>exact eq
  | cons i w ih=>
    intro x hx
    change fderiv ℝ (restTrueCartesianIterated w f) x (endUnitAxis i)=
      fderiv ℝ (restTrueCartesianIterated w g) x (endUnitAxis i)
    exact congrArg (fun L:E→L[ℝ]ℝ=>L (endUnitAxis i)) (ih.eventuallyEq_of_mem (uo.mem_nhds hx)).fderiv_eq

private theorem original_word_congr_germ (f g:E→ℝ)(x:E)(eq:f=ᶠ[𝓝 x]g)(w:List Ix3):
    restTrueCartesianIterated w f x=restTrueCartesianIterated w g x:=by
  obtain ⟨U,h,uo,xu⟩:=( _root_.mem_nhds_iff.mp eq)
  exact original_word_congr_open f g U uo (fun _ hu=>h hu) w xu

theorem c30rTod5_the_actual_smooth_original_field_in_one_of_two_true_local_hands_keeps_the_same_word_in_one_hand
    (f g h : E→ℝ)(U:Set E)(uo:IsOpen U)(fs:ContDiffOn ℝ ∞ f U)
    (gs:ContDiffOn ℝ ∞ g U)(hs:ContDiffOn ℝ ∞ h U)
    (two:∀ x∈U,f x=g x ∨ f x=h x)(w:List Ix3)(x:E)(xu:x∈U):
    restTrueCartesianIterated w f x=restTrueCartesianIterated w g x ∨
      restTrueCartesianIterated w f x=restTrueCartesianIterated w h x:=by
  by_cases he:f=ᶠ[𝓝 x]g
  · exact Or.inl (original_word_congr_germ f g x he w)
  right
  have byOther(y:E)(yu:y∈U)(ne:f y≠g y):
      restTrueCartesianIterated w f y=restTrueCartesianIterated w h y:=by
    have nu:U∈𝓝 y:=uo.mem_nhds yu
    have fe:= (fs.contDiffAt nu).continuousAt
    have ge:= (gs.contDiffAt nu).continuousAt
    have nz:∀ᶠ z in 𝓝 y,f z-g z≠0:=(fe.sub ge).eventually_ne (sub_ne_zero.mpr ne)
    have eg:f=ᶠ[𝓝 y]h:=by
      filter_upwards [nu,nz] with z zu zz
      exact (two z zu).resolve_left (sub_ne_zero.mp zz)
    exact original_word_congr_germ f h y eg w
  let F:=restTrueCartesianIterated w f
  let H:=restTrueCartesianIterated w h
  have fSm:ContDiffOn ℝ ∞ F U:=by
    simpa only [F,←actualOuter_rest_original_cartesian_words_are_same_words] using
      actualGraph_same_smooth_height_words_regular U uo f fs w
  have hSm:ContDiffOn ℝ ∞ H U:=by
    simpa only [H,←actualOuter_rest_original_cartesian_words_are_same_words] using
      actualGraph_same_smooth_height_words_regular U uo h hs w
  change F x=H x
  by_contra neq
  have nu:U∈𝓝 x:=uo.mem_nhds xu
  have out:∀ᶠ y in 𝓝 x,F y-H y≠0:=
    ((fSm.contDiffAt nu).continuousAt.sub ((hSm.contDiffAt nu).continuousAt)).eventually_ne
      (sub_ne_zero.mpr neq)
  apply he
  filter_upwards [nu,out] with y yu hy
  by_contra hz
  exact hy (sub_eq_zero.mpr (byOther y yu hz))

theorem c30rTod5_the_two_actual_Maxwell_frame_hands_transfer_their_common_weighted_terms_to_the_one_smooth_original_field
    {R:ℝ}{k j:ℕ}(f g h:E→ℝ)(fs:ContDiffOn ℝ ∞ f (O R))
    (gs:SS R k j g)(hs:SS R k j h)
    (choose:∀x:E,R<‖x‖→f x=g x ∨ f x=h x):SS R k j f:=by
  refine ⟨fs,fun w=>?_⟩
  obtain ⟨Rg,Rg1,A,Ap,ag⟩:=gs.2 w
  obtain ⟨Rh,Rh1,B,Bp,ah⟩:=hs.2 w
  let T:=max R (max Rg Rh)
  refine ⟨T,Rg1.trans ((le_max_left _ _).trans (le_max_right _ _)),max A B,
    Ap.trans (le_max_left _ _),fun x hx=>?_⟩
  have rr:0≤c30rTod5OriginalPowerLogWeight j x:=pow_nonneg
    (zero_le_one.trans (le_add_of_nonneg_right (Real.log_nonneg
      ((Rg1.trans ((le_max_left _ _).trans (le_max_right _ _))).trans hx.le)))) _
  have compare {a:ℝ}(aB:a≤max A B):
      a*c30rTod5OriginalPowerLogWeight j x/‖x‖^(w.length+k)≤
      max A B*c30rTod5OriginalPowerLogWeight j x/‖x‖^(w.length+k):=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right aB rr) (pow_nonneg (norm_nonneg _) _)
  rcases c30rTod5_the_actual_smooth_original_field_in_one_of_two_true_local_hands_keeps_the_same_word_in_one_hand
    f g h (O R) (rest_actual_exterior_isOpen R) fs gs.1 hs.1 (fun x hx=>choose x hx) w x
      ((le_max_left _ _).trans_lt hx) with eq|eq
  · exact (eq ▸ ag x (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx)).trans (compare (le_max_left _ _))
  · exact (eq ▸ ah x (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx)).trans (compare (le_max_right _ _))

#print axioms c30rTod5_the_actual_smooth_original_field_in_one_of_two_true_local_hands_keeps_the_same_word_in_one_hand
#print axioms c30rTod5_the_two_actual_Maxwell_frame_hands_transfer_their_common_weighted_terms_to_the_one_smooth_original_field
end
end EMClassification.Tod4
