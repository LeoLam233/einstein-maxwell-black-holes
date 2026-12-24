import TOD2_REALIZATION_MP_ACTUAL_EXTERIOR_OBSERVER_PHYSICAL_OVERLAP_R5
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_BLENDED_OBSERVER_FUTURE_R6
import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_OVERLAP_NATIVE_BOTH_FIELDS_R5
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_GLOBAL_HYPERBOLICITY_R10

/-! No old MP observer is used as timelike at the root. On the
true exterior the corrected global direction nevertheless has
exactly its original time orientation, all the way to every root. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1280000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_original_exterior_blended_observer_preserves_same_future_cone
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) :
    let g:=P.actualMPManifoldExteriorMetric
    let T:=P.actualMPManifoldExteriorObserver
    let V:=P.mpActualOriginalExteriorBlendedObserver B
    (∀x,g x (V x) (V x)<0)∧
    ∀x (u:TVec x),FutureCausal g V x u↔FutureCausal g T x u := by
  intro g T V
  let X:=P.actualMPExteriorOpen
  have tOld := P.actual_mp_original_punctured_native_exterior_globally_hyperbolic
  have T0 (x:X):g x (T x) (T x)<0:=tOld.2.2.2.2.2.1 x
  have gL : LorentzSignature g:=tOld.2.2.2.1
  have P0 (x:X) : g x (V x) (V x)<0 ∧ g x (V x) (T x)<0 := by
    by_cases near:∃i,P.mpActualOriginalExteriorRadius i x<B.width i
    · obtain ⟨i,I⟩:=near
      let U:=knSignedOpenRadial (-(B.width i)) (B.width i)
      let K:=MPActualSignedCollar (B.width i)
      let _ : ChartedSpace KNFourProductModel K:=knActualCarrierCharts U
      let _ : ChartedSpace E K:=actualLinearReceivingChartedSpace knProductToPublishedModel
      let e:=B.transitions P i
      have X₀:x∈e.target:=I
      let z:=e.symm x
      have Z:z∈e.source:=e.map_target X₀
      let N:=originalMPNativeCollarBlendedObserver (B.width i) (B.clock i) z
      have Tm := P.mp_actual_original_single_observer_overlap_genuine_tangent B i z Z
      have ex : e z=x:=e.right_inv X₀
      have NX : mpActualSignedProductMetric U P i 1 z N N<0 :=
        (P.mp_actual_original_blended_signed_observer_keeps_the_same_full_future_cone B i).1 z
      have G := (P.mp_actual_both_original_native_fields_agree_on_same_physical_overlap i 1 (B.width i)
        (by norm_num) (B.width_pos i) B.polarAnchor (B.positiveSep P i)
        (fun r m H=>(B.physicalRoom i r m H).2.1) z Z N N).1
      change g (e z) (mfderiv STModel STModel e z N) (mfderiv STModel STModel e z N)=_ at G
      have N₀ : (show E from mfderiv STModel STModel e z N)=V (e z):=Tm
      have J := (congrArg₂ (fun a b:E=>g (e z) a b) N₀ N₀).symm.trans G
      rw [ex] at J
      have vneg : g x (V x) (V x)<0 := J.symm ▸ NX
      refine ⟨vneg,?_⟩
      let r:=P.mpActualOriginalExteriorRadius i x
      let s:=originalMPNativeObserverBump (B.width i) r
      have Rp : 0<r:=(norm_MP_actual_ambient_radius_smooth_away _ _
        (P.actual_mp_exterior_in_original_spatial_model x i)).2
      have C := (mp_actual_original_observer_bump_pays_both_true_plateaux (B.width i) (B.width_pos i)).2.1 r
      let d:=B.clock i+(P.mass i/r+P.actualMPRegularBase i)^2
      have d0 : 0<d := add_pos_of_pos_of_nonneg (B.clock_pos i) (sq_nonneg _)
      have tf : axisRead 0 (V x)>0 := by
        change 0<axisRead 0 (P.mpActualOriginalExteriorBlendedObserver B x)
        rw [P.mp_actual_original_exterior_blend_reads_selected_native_piece B i x I]
        unfold mpActualOriginalExteriorObserverCorrection
        dsimp only
        rw [map_add,map_smul,(actual_mp_assemble_cartesian_reads_both_true_coordinates _).1]
        have E₀ : axisRead 0 (eAxis 0)=1:=by simp [axisRead,eAxis]
        rw [E₀]
        change 0<1+s*(d-1)
        have A : 1+s*(d-1)=1-s+s*d := by ring
        rw [A]
        by_cases S:s=1
        · simpa only [S,sub_self,one_mul,zero_add] using d0
        · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne C.2 S)) (mul_nonneg C.1 d0.le)
      have W : P.actualMPManifoldExteriorMetric x (V x) (P.actualMPManifoldExteriorObserver x)<0 := by
        rw [P.actual_mp_manifold_ext_same_observer_signature_and_contraction.2 x (V x)]
        have Hy : 0<P.H ⟨normMPNativeSpatialProjection x.val,P.actual_mp_exterior_in_original_spatial_model x⟩ :=
          zero_lt_one.trans_le (norm_mp_actual_harmonic_margin P _).1
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr (sq_pos_of_pos Hy))) tf
      exact W
    · have H : ∀i,B.width i≤P.mpActualOriginalExteriorRadius i x:=fun i=>not_lt.mp (fun N=>near ⟨i,N⟩)
      have E₀:V x=T x:=P.mp_actual_original_exterior_blend_off_all_patches_is_stationary B x H
      rw [E₀]
      exact ⟨T0 x,T0 x⟩
  refine ⟨fun x=>(P0 x).1,fun x u=>?_⟩
  obtain ⟨A,R⟩:=gL x
  have W := (actual_lorentz_same_future_observers_can_be_interpolated (g x) A R
    (T x) (V x) (T0 x) (P0 x).1 (P0 x).2 1 zero_le_one le_rfl).2
  have NZ (J:g x u (V x)<0∨g x u (T x)<0):u≠0 := by
    intro H
    rcases J with J|J <;> rw [H,map_zero,zero_apply] at J <;> exact (lt_irrefl _) J
  have E₁ : ((1-(1:ℝ)) • (T x:E)+(1:ℝ) • (V x:E))=(V x:E) := by
    rw [sub_self,zero_smul,one_smul,zero_add]
  have E₂ := congrArg (fun a:E=>g x u a) E₁
  constructor
  · intro C
    exact ⟨C.1,(W u (NZ (Or.inl C.2)) C.1).mp (E₂.trans_lt C.2)⟩
  · intro C
    exact ⟨C.1,E₂.symm.trans_lt ((W u (NZ (Or.inr C.2)) C.1).mpr C.2)⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_exterior_blended_observer_preserves_same_future_cone
