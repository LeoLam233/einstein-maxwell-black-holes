import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_SPACETIME_OWNS_SMOOTH_FIXED_SIGN_MAXWELL_AND_KOMAR_COVECTORS_AND_IDENTIFIES_THE_TRUE_ERNST_PRIMITIVE_DERIVATIVES_ON_ITS_OWN_SIDE_M100
import C30RTod5TheSameConnectedPhysicalRoomCarriesItsLiteralPositiveOrientationAndFullSignedHodgeRowsWithoutNewFields
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod3.Recovery Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
/-- Each covector is read in the *same* native spacetime chart. Even off the
physical positive side the unsigned metric and generator are actual smooth
spacetime fields; only the orientation label is continued by its positive-side
constant. No claim here is made at a missing spacetime point. -/
theorem the_signed_native_material_receiving_chart_itself_pays_the_three_original_ernst_radial_rows_with_the_same_stationary_generator_and_true_positive_side_orientation
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {Z:Type*}[NormedAddCommGroup Z][NormedSpace ℝ Z] (p:M)(f:Z→SpaceTimeModel)
    (V U:Set Z)(vo:IsOpen V)(sub:U⊆V)(conn:IsPreconnected U)(x₀:Z)(hx₀:x₀∈U)
    (fs:ContDiffOn ℝ ∞ f V)(valid:MapsTo f V (extChartAt STModel p).target)
    (live:∀x∈U,(extChartAt STModel p).symm (f x)∈H.outside)
    (rad:Z→Z)(rs:ContDiffOn ℝ ∞ rad V):
    let J:Z→M:=(extChartAt STModel p).symm∘f
    ∃ (σ:ℝ)(a b v:Z→ℝ),(σ=1 ∨ σ= -1) ∧ (∀x∈U,D.orientation.sign p (f x)=σ) ∧
      ContDiffOn ℝ ∞ a V ∧ ContDiffOn ℝ ∞ b V ∧ ContDiffOn ℝ ∞ v V ∧
      ∀x∈U,let n:=mfderiv 𝓘(ℝ,Z) STModel J x (rad x)
        a x=H.F (J x) (H.T (J x)) n ∧
        b x=actualOrientedDual D.orientation H.g H.F (J x) (H.T (J x)) n ∧
        v x=actualOrientedDual D.orientation H.g (actualExteriorOne (fun q=>H.g q (H.T q))) (J x) (H.T (J x)) n:=by
  intro J
  let χ:=extChartAt STModel p
  let σ:=D.orientation.sign p (f x₀)
  have sig:=c30rTod5_an_actual_connected_positive_material_room_has_one_fixed_sign_of_the_same_original_orientation
    D.orientation p f U conn (fs.continuousOn.mono sub) (fun x h=>⟨valid (sub h),live x h⟩) x₀ hx₀
  let G:=coordTensor H.g p
  let F:=coordTensor H.F p
  let K:=actualExteriorOne (fun q=>H.g q (H.T q))
  let T:=writtenGenerator H.flow p
  let E:SpaceTimeModel→SpaceTimeModel→L[ℝ]ℝ:=fun z=>chartB F z (T z)
  let B:SpaceTimeModel→SpaceTimeModel→L[ℝ]ℝ:=fun z=>chartB (writtenFixedHodge G F σ) z (T z)
  let O:SpaceTimeModel→SpaceTimeModel→L[ℝ]ℝ:=fun z=>chartB (writtenFixedHodge G (coordTensor K p) σ) z (T z)
  have hs:=kn_actual_a_single_original_physical_ADM_receipt_on_a_native_ambient_chart_identifies_its_three_true_primitive_differentials_with_explicit_smooth_fixed_sign_Maxwell_and_Komar_rows_on_every_event_of_the_registered_original_side H D p σ
  have es:ContDiffOn ℝ ∞ E χ.target:=hs.1
  have bs:ContDiffOn ℝ ∞ B χ.target:=hs.2.1
  have os:ContDiffOn ℝ ∞ O χ.target:=hs.2.2.1
  let n:Z→SpaceTimeModel:=fun x=>fderiv ℝ f x (rad x)
  have ns:ContDiffOn ℝ ∞ n V:=(fs.fderiv_of_isOpen vo (by simp)).clm_apply rs
  have eqrow (Q:MetricField M) (x:Z) (hx:x∈U):
      physicalOneCoord Q H.T p (f x) (n x)=Q (J x) (H.T (J x)) (mfderiv 𝓘(ℝ,Z) STModel J x (rad x)):=by
    have hxv:=sub hx
    have ht:=valid hxv
    have back:MDifferentiableAt STModel STModel χ.symm (f x):=
      ((contMDiffOn_extChartAt_symm (I:=STModel) (n:=∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds ht)).mdifferentiableAt (by simp)
    have fd:MDifferentiableAt 𝓘(ℝ,Z) STModel f x:=
      (contMDiffAt_iff_contDiffAt.mpr ((fs x hxv).contDiffAt (vo.mem_nhds hxv))).mdifferentiableAt (by simp)
    have chain:=mfderiv_comp_apply (I:=𝓘(ℝ,Z)) (I':=STModel) (I'':=STModel) (g:=χ.symm) (f:=f) x back fd (rad x)
    rw [mfderiv_eq_fderiv] at chain
    exact congrArg (fun u=>Q (J x) (H.T (J x)) u) chain.symm
  refine ⟨σ,(fun x=>(E (f x)) (n x)),(fun x=>(B (f x)) (n x)),(fun x=>(O (f x)) (n x)),
    sig.1,sig.2,(es.comp fs valid).clm_apply ns,(bs.comp fs valid).clm_apply ns,(os.comp fs valid).clm_apply ns,?_⟩
  intro x hx
  have ht:=valid (sub hx)
  have hσ:D.orientation.sign p (f x)=σ:=sig.2 x hx
  have er(Q:MetricField M):physicalOneCoord Q H.T p (f x)=chartB (coordTensor Q p) (f x) (T (f x)):=
    kn_actual_a_native_spacetime_covector_from_contracting_any_genuine_two_tensor_with_the_original_Killing_field_is_read_in_its_full_written_chart H p Q (f x) ht
  have dual(Q:MetricField M):physicalOneCoord (actualOrientedDual D.orientation H.g Q) H.T p (f x)=
      chartB (writtenFixedHodge G (coordTensor Q p) σ) (f x) (T (f x)):=by
    rw [er]
    have ent(i j:Ix4):coordTensor (actualOrientedDual D.orientation H.g Q) p (f x) i j=
        writtenFixedHodge G (coordTensor Q p) σ (f x) i j:=by
      rw [actualOrientedDual_chart_receipt D.orientation H.g Q H.lorentz p (f x) ht (live x hx) i j,hσ]
      rfl
    apply ContinuousLinearMap.ext
    intro u
    rw [chartB_eval,chartB_eval]
    simp_rw [ent]
  exact ⟨(congrArg (fun l:SpaceTimeModel→L[ℝ]ℝ=>l (n x)) (er H.F).symm).trans (eqrow _ x hx),
    (congrArg (fun l:SpaceTimeModel→L[ℝ]ℝ=>l (n x)) (dual H.F).symm).trans (eqrow _ x hx),
    (congrArg (fun l:SpaceTimeModel→L[ℝ]ℝ=>l (n x)) (dual K).symm).trans (eqrow _ x hx)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_signed_native_material_receiving_chart_itself_pays_the_three_original_ernst_radial_rows_with_the_same_stationary_generator_and_true_positive_side_orientation
