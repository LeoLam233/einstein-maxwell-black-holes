
import TOD2_REALIZATION_KN_ACTUAL_REST_TAIL_IN_SAME_METRIC_AND_CUT_ROOMS_R6_M1
import TOD2_REALIZATION_ACTUAL_AFFINE_MARKED_CUT_HAS_SAME_CLOCK_NORMAL_R5
import TOD2_REALIZATION_ACTUAL_FAR_OPEN_CUT_ORIGINAL_END_ASSEMBLY_R3
import TOD2_REALIZATION_KN_ACTUAL_ORIGINAL_CUT_WITH_TRUE_TEMPORAL_GRAPH_R3

/-! Original KN marked end, with its actual future unit normal,
actual h and K, and the very same stationary generator. -/
namespace EMClassification.KNConverse
open Set Function Filter Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2350000
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]

theorem kn_actual_original_KN_cut_owns_one_AFFalloff_and_future_T_end
    (P:Parameters) (ρ τ R₀:ℝ) (hρ:0<ρ) (g:MetricField M) (G:SmoothTwoTensor g) (L:LorentzSignature g)
    (V T:(x:M)→TVec x) :
    let U:=knActualShiftedFourCartesianOpen P
    let S:=knActualShiftedCartesianOpen P
    let A:=knActualCompactWrittenMetric P
    let q:=knActualOriginalCutGraph P ρ τ hρ
    ∀(j:S→M) (_je:IsEmbedding j) (_js:ContMDiff CutModel STModel ∞ j) (s₀:S)
      (f:U→M) (_Fs:ContMDiff STModel STModel ∞ f) (J:U→E≃L[ℝ]E),
      (∀x:S,j x=f (knActualCartesianWrite P (q x)))→
      (∀z,(J z).toContinuousLinearMap=mfderiv STModel STModel f z)→
      (∀z:U,knActualShiftedCompactDelta P (‖spatialOf z.val‖⁻¹)≠0→∀u v:E,
        g (f z) (J z u) (J z v)=chartB A z.val u v)→
      (∀z:U,0<axisRead 0 ((J z).symm (V (f z))))→
      (∀z:U,∀u:E,FutureCausal g V (f z) (J z u)↔g (f z) (J z u) (J z u)≤0∧0<axisRead 0 u)→
      (∀z:U,T (f z)=J z (eAxis 0))→
        ∃ R≥max 1 (max R₀ (outer P+2*ρ-P.M)),
        ∃ Q:∀x:SpaceModel,R<‖x‖→x∈S,∃ En:OriginalAsymptoticEnd g V j,
        En.R₀=R∧En.ι=j∘originalSameFarCutChart S R Q s₀∧
        (∀x:SpaceModel,∀X:R<‖x‖,En.ι x=f (knActualCartesianWrite P (q ⟨x,Q x X⟩)))∧
        ∀x:SpaceModel,R<‖x‖→FutureTimelike g V (En.ι x) (T (En.ι x)) := by
  intro U S A q j je js s₀ f Fs J eq DJ m Obs FT Te
  let b:=originalActualAffineCartesianTimeSlice τ
  obtain ⟨R,R₁,Af,Room⟩:=kn_actual_one_cofinal_rest_tail_stays_in_entire_native_regular_room P ρ τ R₀ hρ.le
  have bound:outer P+2*ρ-P.M≤R:=((le_max_right _ _).trans (le_max_right _ _)).trans R₁
  have Q (x:SpaceModel) (X:R<‖x‖):x∈S:=by
    change outer P-P.M<‖x‖
    linarith only [bound,X,hρ]
  let y (x:SpaceModel) (X:R<‖x‖):U:=knActualCartesianWrite P (q ⟨x,Q x X⟩)
  let ι:=j∘originalSameFarCutChart S R Q s₀
  have Y (x:SpaceModel) (X:R<‖x‖):b x=(y x X).val:=by
    symm
    apply kn_actual_original_cut_far_real_cartesian_marking P ρ τ hρ
    linarith only [bound,X]
  have I (x:SpaceModel) (X:R<‖x‖):ι x=f (y x X):=by
    change j (originalSameFarCutChart S R Q s₀ x)=_
    rw [show originalSameFarCutChart S R Q s₀ x=(⟨x,Q x X⟩:S) from dite_eq_left X]
    exact eq _
  have Uroom (x:SpaceModel) (X:R<‖x‖): (y x X).val∈restTail R:=by
    rw [←Y x X]
    change R<‖spatialOf (b x)‖
    have P₀:spatialOf (b x)=x:=(kn_actual_shifted_Cartesian_spatial_projection_is_published (b x)).symm.trans
      (kn_actual_cartesian_projection_of_same_axes τ x 0).2.2
    rw [P₀]
    exact X
  -- Restrict the written metric equality to an actual outer open subchart
  -- where every relevant coefficient and its inverse are regular.
  have sp:Continuous spatialOf:=knActualCartesianSpatialCL.continuous.congr kn_actual_shifted_Cartesian_spatial_projection_is_published
  let W:Opens E:=⟨restTail R,isOpen_lt continuous_const sp.norm⟩
  let p:W→U:=fun z=>⟨z.val,(Room z.val z.property).1⟩
  have ps:ContMDiff STModel STModel ∞ p:=
    (ContMDiff.subtypeVal_comp_iff U p).mp (contMDiff_subtype_val (I:=STModel) (U:=W))
  have dp (z:W) (u:E):(mfderiv STModel STModel p z u:E)=u:=by
    have d := mfderiv_comp_apply z
      ((contMDiff_subtype_val (I:=STModel) (U:=U) (n:=∞)).contMDiffAt.mdifferentiableAt (by simp))
      (ps.contMDiffAt.mdifferentiableAt (by simp)) u
    change (mfderiv STModel STModel (Subtype.val:W→E) z u:E)=
      (mfderiv STModel STModel (Subtype.val:U→E) (p z) (mfderiv STModel STModel p z u):E) at d
    have left := actual_euclidean_open_subtype_inclusion_derivative_is_true_identity W z u
    have right := actual_euclidean_open_subtype_inclusion_derivative_is_true_identity U (p z)
      (mfderiv STModel STModel p z u)
    exact (d.trans right).symm.trans left
  let k:=f∘p
  let D:=J∘p
  have ks:ContMDiff STModel STModel ∞ k:=Fs.comp ps
  have dk (z:W):(D z).toContinuousLinearMap=mfderiv STModel STModel k z:=by
    apply ContinuousLinearMap.ext
    intro u
    have P₀:=mfderiv_comp_apply z (Fs.contMDiffAt.mdifferentiableAt (by simp))
      (ps.contMDiffAt.mdifferentiableAt (by simp)) u
    exact (congrArg (fun a:E→L[ℝ]E=>a u) (DJ (p z))).trans
      ((congrArg (fun v:E=>(mfderiv STModel STModel f (p z) v:E)) (dp z u).symm).trans P₀.symm)
  let z (x:SpaceModel) (X:R<‖x‖):W:=⟨(y x X).val,Uroom x X⟩
  have M₀ (w:W) (u v:E):g (k w) (D w u) (D w v)=chartB A w.val u v:=
    m (p w) (Room w.val w.property).2.2.1 u v
  have i₀ (x:SpaceModel) (X:R<‖x‖):ι x=k (z x X):=I x X
  have RC (x:SpaceModel) (X:R<‖x‖) :=
    (kn_actual_same_shifted_cartesian_outer_room_regular P).2.2 (z x X).val (Room _ (z x X).property).2.1
  obtain ⟨n,Normal,_,Shapes⟩:=original_actual_marked_affine_cut_pays_same_normal_and_two_fundamental_forms
    W k ks g G L V A D dk M₀ R τ ι z Y i₀
    (fun x X=>⟨(RC x X).1,(RC x X).2.1,(RC x X).2.2,(Room _ (z x X).property).2.2.2.2⟩)
    (fun x X=>Obs (y x X))
  have AF : AFFalloff R 1 (endH g ι) (endK g ι n):=by
    obtain ⟨p₀,H,K⟩:=Af
    refine ⟨p₀,fun i j=>?_,fun i j=>?_⟩
    · apply original_actual_derivative_falloff_transfers_on_exact_same_open_tail _ _ R 1 2 _ (H i j)
      intro x X
      exact congrArg (fun v:ℝ=>v-(if i=j then 1 else 0)) (Shapes x X i j).1
    · rw [show (1:ℝ)+1=2 by norm_num] at K ⊢
      apply original_actual_derivative_falloff_transfers_on_exact_same_open_tail _ _ R 2 1 _ (K i j)
      exact fun x X=>(Shapes x X i j).2
  obtain ⟨En,Eι,Er,_⟩:=original_actual_physical_end_on_same_euclidean_cut S j je js g V R 1
    (zero_lt_one.trans_le ((le_max_left _ _).trans R₁)) Q s₀ n Normal AF
  have EI (x:SpaceModel) (X:R<‖x‖):En.ι x=f (y x X):=by rw [Eι]; exact I x X
  refine ⟨R,R₁,Q,En,Er,Eι,EI,?_⟩
  intro x X
  rw [EI x X,Te (y x X)]
  have neg : g (f (y x X)) (J (y x X) (eAxis 0)) (J (y x X) (eAxis 0))<0:=by
    rw [m _ (Room _ (Uroom x X)).2.2.1,chartB_axes]
    exact (Room _ (Uroom x X)).2.2.2.1
  have F₀ := (FT (y x X) (eAxis 0)).mpr ⟨neg.le,by simp [axisRead,eAxis]⟩
  exact ⟨neg,F₀.2⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_KN_cut_owns_one_AFFalloff_and_future_T_end
