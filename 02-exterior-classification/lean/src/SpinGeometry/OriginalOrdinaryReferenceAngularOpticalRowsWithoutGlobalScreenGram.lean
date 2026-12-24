import TOD6_OTHER_END_ACTUAL_THE_BARE_ORDINARY_PHYSICAL_HORIZON_POSSESSES_ONE_NATIVE_SCREEN_ROOM_WITH_FIXED_OPEN_ALL_ORDERS_SMOOTHNESS_TRUE_METRIC_ROWS_AND_THE_EXACT_SAME_GENERATOR_EQUIVALENCE_R6
import TOD6_OTHER_END_ACTUAL_EITHER_ORDINARY_TIME_SIDE_HAS_NONNEGATIVE_ORIGINAL_STATIONARY_SQUARE_AT_THE_TRUE_POINT

/-! A material parametrization needs no independently marked
positive screen Gram. Its true derivative lands in the kernel of
the actual local transverse height. In that same null sheet the
screen pairing forces every nonpositive tangent square to be
zero and pairs its tangent against every material column by zero.
This is invariant under reversal to the original past side. -/
namespace EMClassification
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S Ω:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [TopologicalSpace Ω] [ChartedSpace (ℝ×ℝ) Ω]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ Ω]

local notation "I" => RModel.prod 𝓘(ℝ,ℝ×ℝ)
local notation "J" => 𝓘(ℝ,OriginalGeneratorTubeParameters)

private theorem c30r_physical_map_into_the_actual_ordinary_zero_face_has_its_true_transverse_jet_zero
    {H:ClassificationInput (M:=M) (S:=S)}
    (W:ℝ×Ω→M) (w:ℝ×Ω) (F:OriginalNormalizedSmoothNullLeafRoom H (W w))
    (ws:MDifferentiableAt I STModel W w) (h:∀ᶠ z in 𝓝 w,W z∈H.HplusClosed)
    (u:TangentSpace I w) :
    (mfderiv STModel J F.read (W w) (mfderiv I STModel W w u)).2.2=0:=by
  let p:=W w
  let B:OriginalGeneratorTubeParameters→L[ℝ]ℝ:=
    (ContinuousLinearMap.snd ℝ (ℝ×ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ((ℝ×ℝ)×ℝ))
  have reg:MDifferentiableAt STModel J F.read p:=F.read_regular.mdifferentiableAt (by simp)
  have fc:ContinuousAt (F.read∘W) w:=reg.continuousAt.comp ws.continuousAt
  have fc0:Tendsto (F.read∘W) (𝓝 w) (𝓝 0):=by
    simpa only [Function.comp_apply,F.read_center] using fc.tendsto
  have inv:∀ᶠ z in 𝓝 w,F.toPhysical (F.read (W z))=W z :=
    ws.continuousAt.eventually F.event_inverse
  have onFace:(B∘(F.read∘W))=ᶠ[𝓝 w](fun _=>0):=by
    filter_upwards [inv,fc0.eventually F.native_face,h] with z hz hface zH
    have point:F.toPhysical (F.read (W z))∈H.HplusClosed:=hz.symm ▸ zH
    exact hface.2.1.mp point
  have zd:mfderiv I RModel (B∘(F.read∘W)) w=0:=by
    have same : mfderiv I RModel (B∘(F.read∘W)) w =
        mfderiv I RModel (fun _ : ℝ×Ω=> (0:ℝ)) w := onFace.mfderiv_eq
    ext v <;> simp [same] <;> rfl
  have Bd:MDifferentiableAt J RModel B (F.read p):=
    mdifferentiableAt_iff_differentiableAt.mpr B.differentiableAt
  have Br:mfderiv J RModel B (F.read p)=B:=by rw [mfderiv_eq_fderiv,B.fderiv]
  have c₁:=mfderiv_comp_apply w Bd (reg.comp w ws) u
  change mfderiv I RModel (B∘(F.read∘W)) w u=
    mfderiv J RModel B (F.read p) (mfderiv I J (F.read∘W) w u) at c₁
  rw [zd,Br,mfderiv_comp_apply w reg ws] at c₁
  exact c₁.symm

theorem ClassificationInput.the_same_actual_ordinary_material_face_owns_zero_stationary_rows_from_its_own_transverse_jet_without_a_global_screen_Gram
    (H:ClassificationInput (M:=M) (S:=S)) (W:ℝ×Ω→M) (w:ℝ×Ω)
    (ordinary:W w∈H.Hplus) (side:∀ᶠ z in 𝓝 w,W z∈H.HplusClosed)
    (ws:MDifferentiableAt I STModel W w)
    (a:TangentSpace I w)
    (lower:H.g (W w) (mfderiv I STModel W w a) (mfderiv I STModel W w a)≤0) :
    H.g (W w) (mfderiv I STModel W w a) (mfderiv I STModel W w a)=0 ∧
    ∀v:TangentSpace I w,H.g (W w) (mfderiv I STModel W w a) (mfderiv I STModel W w v)=0:=by
  obtain ⟨F⟩:=H.the_original_ordinary_null_sheet_produces_a_genuine_foliation_room_which_is_smooth_on_fixed_open_neighborhoods_and_reads_the_same_actual_screen_metric (W w) ordinary
  let d:=mfderiv I STModel W w
  let r:=fun v:TVec (W w)=>(mfderiv STModel J F.read (W w) v).2.1
  have kernel(v:TangentSpace I w):(mfderiv STModel J F.read (W w) (d v)).2.2=0:=
    c30r_physical_map_into_the_actual_ordinary_zero_face_has_its_true_transverse_jet_zero W w F ws side v
  have screen(x y:TangentSpace I w):
      H.g (W w) (d x) (d y)=(r (d x)).1*(r (d y)).1+(r (d x)).2*(r (d y)).2:=
    F.the_true_original_tangent_metric_is_the_Euclidean_bilinear_form_of_the_native_angular_manifold_read_on_the_kernel_of_the_same_true_transverse_height
      (d x) (d y) (kernel x) (kernel y)
  change H.g (W w) (d a) (d a)≤0 at lower
  rw [screen] at lower
  have one:(r (d a)).1=0:=by
    by_contra hn
    nlinarith only [lower,sq_pos_of_ne_zero hn,sq_nonneg (r (d a)).2]
  have two:(r (d a)).2=0:=by
    by_contra hn
    nlinarith only [lower,sq_pos_of_ne_zero hn,sq_nonneg (r (d a)).1]
  have zero(v:TangentSpace I w):H.g (W w) (d a) (d v)=0:=by
    simp only [screen,one,two,zero_mul,zero_add]
  exact ⟨zero a,zero⟩

theorem ClassificationInput.either_true_ordinary_material_side_with_the_same_actual_scaled_stationary_tangent_has_zero_optical_angular_rows_without_a_prescribed_screen_Gram
    (H:ClassificationInput (M:=M) (S:=S)) (up:Bool) (W:ℝ×Ω→M) (w:ℝ×Ω) (α:ℝ)
    (ordinary:W w∈(if up then H.Hplus else H.Hminus))
    (side:∀ᶠ z in 𝓝 w,W z∈(if up then H.HplusClosed else H.HminusClosed))
    (ws:MDifferentiableAt I STModel W w)
    (a:TangentSpace I w) (tangent:mfderiv I STModel W w a=α • H.T (W w))
    (lower:H.g (W w) (α • H.T (W w)) (α • H.T (W w))≤0):
    H.g (W w) (α • H.T (W w)) (α • H.T (W w))=0 ∧
    ∀v:TangentSpace I w,H.g (W w) (α • H.T (W w)) (mfderiv I STModel W w v)=0:=by
  have l:H.g (W w) (mfderiv I STModel W w a) (mfderiv I STModel W w a)≤0:=by
    rwa [tangent]
  have z:H.g (W w) (mfderiv I STModel W w a) (mfderiv I STModel W w a)=0 ∧
      ∀v:TangentSpace I w,H.g (W w) (mfderiv I STModel W w a) (mfderiv I STModel W w v)=0:=by
    cases up with
    | true=>
      exact H.the_same_actual_ordinary_material_face_owns_zero_stationary_rows_from_its_own_transverse_jet_without_a_global_screen_Gram
        W w ordinary side ws a l
    | false=>
      let H':=H.horizonTimeReverse
      have x:W w∈H.Hminus:=ordinary
      have o:W w∈H'.Hplus:=⟨H.horizonTimeReverse_future_horizon.symm ▸ x.1,
        H.horizonTimeReverse_chronoFuture.symm ▸ x.2⟩
      have f:∀ᶠ y in 𝓝 w,W y∈H'.HplusClosed:=side.mono (fun y hy=>H.horizonTimeReverse_future_horizon.symm ▸ hy)
      exact H'.the_same_actual_ordinary_material_face_owns_zero_stationary_rows_from_its_own_transverse_jet_without_a_global_screen_Gram
        W w o f ws a l
  rwa [tangent] at z
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_same_actual_ordinary_material_face_owns_zero_stationary_rows_from_its_own_transverse_jet_without_a_global_screen_Gram
#print axioms EMClassification.ClassificationInput.either_true_ordinary_material_side_with_the_same_actual_scaled_stationary_tangent_has_zero_optical_angular_rows_without_a_prescribed_screen_Gram
