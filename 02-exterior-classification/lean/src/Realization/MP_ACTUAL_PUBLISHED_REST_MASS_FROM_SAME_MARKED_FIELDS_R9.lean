import TOD2_REALIZATION_MP_ACTUAL_NATIVE_METRIC_REST_MONOPOLE_TAIL_R3
import TOD2_REALIZATION_MP_ACTUAL_FAR_MARKED_CUT_AND_STATIONARY_TAIL_R2
import TOD2_REALIZATION_MP_ACTUAL_PUBLISHED_MODEL_MATCHES_NATIVE_SAME_FIELDS_R9
import CLASSIFICATION_TARGET_G_R2

/-! Read the prescribed mass using the very same physical stationary
exterior and marked selected end. The rest chart is the restriction
of the original Cartesian diffeomorphism, not a fitted mass graph. -/
namespace EMClassification.MPCenters
open Set Function Filter Topology TopologicalSpace ConverseGlue KNConverse
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2250000
local notation "E" => SpaceTimeModel
variable {k:ℕ}
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_selected_end_reads_same_rest_normalization
    (P:MPCenters k) (H:ClassificationInput (M:=M) (S:=S))
    (f:P.actualMPExteriorOpen→M) (J:P.actualMPExteriorOpen→E≃L[ℝ]E)
    (g:∀x u v,H.g (f x) (J x u) (J x v)=P.actualMPManifoldExteriorMetric x u v)
    (T:∀x,H.T (f x)=J x (eAxis 0))
    (mark:∀x:SpaceModel,H.selectedEnd.R₀<‖x‖→∃w:P.Exterior,w.val=WithLp.ofLp x∧
      H.selectedEnd.ι x=f (P.mpActualOriginalNativeCartesianStationaryProduct (0,w))) :
    NormalizesAtEnd H 1 := by
  refine ⟨zero_lt_one,?_⟩
  intro ε Eps
  obtain ⟨R,RP,C,CP,Mono⟩:=mp_actual_native_metric_reads_full_rest_monopole_far P
  let m:=∑i:Fin k,P.mass i
  let Q:=max (max H.R R) (max 1 ((2*m+C)/ε))
  refine ⟨Q,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro x X
  have XH : H.R<‖x‖:=((le_max_left H.R R).trans (le_max_left _ _)).trans_lt X
  have XR : R<‖x‖:=((le_max_right H.R R).trans (le_max_left _ _)).trans_lt X
  have X1 : 1<‖x‖:=((le_max_left (1:ℝ) ((2*m+C)/ε)).trans (le_max_right _ _)).trans_lt X
  have Xq : (2*m+C)/ε<‖x‖:=((le_max_right (1:ℝ) ((2*m+C)/ε)).trans (le_max_right _ _)).trans_lt X
  obtain ⟨w,W,F⟩:=mark x (H.beyond_original_radius.trans XH)
  let y:=P.mpActualOriginalNativeCartesianStationaryProduct (0,w)
  have S₀ : spatialOf y.val=x:=by
    have L : normMPNativeSpatialProjection y.val=WithLp.ofLp x:=
      (actual_mp_assemble_cartesian_reads_both_true_coordinates (0,w.val)).2.trans W
    exact congrArg (fun u:Spatial=>(WithLp.toLp 2 u:SpaceModel)) L
  have C₀:=Mono y.val (S₀.symm ▸ XR) 0 0
  have C₁ : |P.actualMPFullNativeMetric y.val 0 0 - decayMonopole m y.val 0 0|≤C/‖x‖^2:=by
    simpa only [S₀] using C₀
  have hD : decayMonopole m y.val 0 0= -1+2*m/‖x‖:=by
    unfold decayMonopole eta
    rw [S₀]
    simp
  rw [hD] at C₁
  change |H.g (H.selectedEnd.ι x) ((1:ℝ) • H.T _) ((1:ℝ) • H.T _)+1|<ε
  rw [F,one_smul,T,g]
  change |chartB P.actualMPFullNativeMetric y.val (eAxis 0) (eAxis 0)+1|<ε
  rw [chartB_axes]
  have m0 : 0≤m:=Finset.sum_nonneg (fun i _=>(P.mass_pos i).le)
  have xp : 0<‖x‖:=zero_lt_one.trans X1
  have O: |P.actualMPFullNativeMetric y.val 0 0+1|≤C/‖x‖^2+2*m/‖x‖:=by
    rw [show P.actualMPFullNativeMetric y.val 0 0+1=
      (P.actualMPFullNativeMetric y.val 0 0-(-1+2*m/‖x‖))+2*m/‖x‖ by ring]
    exact (abs_add_le _ _).trans
      (add_le_add C₁ ((abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) m0) xp.le)).le))
  have U : C/‖x‖^2≤ C/‖x‖:=div_le_div_of_nonneg_left CP xp (by nlinarith only [mul_nonneg xp.le (sub_nonneg.mpr X1.le)])
  have v : (C+2*m)/‖x‖<ε:=(div_lt_iff₀ xp).mpr (by
    have h := (div_lt_iff₀ Eps).mp Xq
    linarith only [h,mul_comm ε ‖x‖])
  have U₀ : C/‖x‖^2+2*m/‖x‖≤(C+2*m)/‖x‖:=by
    rw [add_div]
    exact add_le_add_left U _
  exact O.trans_lt (U₀.trans_lt v)

theorem mp_actual_same_original_selected_end_and_metric_pay_published_rest_mass
    (P:MPCenters k) (H:ClassificationInput (M:=M) (S:=S))
    (f:P.actualMPExteriorOpen→M) (D:IsOpen (range f)) (HD:H.outside=range f)
    (J:P.actualMPExteriorOpen→E≃L[ℝ]E)
    (g:∀x u v,H.g (f x) (J x u) (J x v)=P.actualMPManifoldExteriorMetric x u v)
    (T:∀x,H.T (f x)=J x (eAxis 0))
    (mark:∀x:SpaceModel,H.selectedEnd.R₀<‖x‖→∃w:P.Exterior,w.val=WithLp.ofLp x∧
      H.selectedEnd.ι x=f (P.mpActualOriginalNativeCartesianStationaryProduct (0,w)))
    (C:ChartDiffeo H.outside (MPregion P))
    (C₀:∀x:P.actualMPExteriorOpen,C.toFun (f x)=x.val∧C.invFun x.val=f x)
    (C₁:∀x:P.actualMPExteriorOpen,∀u:E,(mfderiv STModel STModel C.invFun x.val u:E)=J x u) :
    ReadsRestMassAt H (∑i:Fin k,P.mass i) 1 := by
  let m:=∑i:Fin k,P.mass i
  obtain ⟨r,r0,K,K0,Mono⟩:=mp_actual_native_metric_reads_full_rest_monopole_far P
  let R:=max r (1+∑i:Fin k,‖(WithLp.toLp 2 (P.center i):SpaceModel)‖)
  have RP : 0<R:=r0.trans_le (le_max_left _ _)
  have hR (i:Fin k) : ‖(WithLp.toLp 2 (P.center i):SpaceModel)‖≤R:=by
    have U:=Finset.single_le_sum (f:=fun i:Fin k=>‖(WithLp.toLp 2 (P.center i):SpaceModel)‖)
      (fun _ _=>norm_nonneg _) (Finset.mem_univ i)
    exact U.trans ((le_add_of_nonneg_left zero_le_one).trans (le_max_right _ _))
  have Q : restTail R⊆MPregion P:=by
    intro z Z i Bad
    have Coord : spatialOf z=(WithLp.toLp 2 (P.center i):SpaceModel):=congrArg (fun v:Spatial=>(WithLp.toLp 2 v:SpaceModel)) Bad
    exact (not_lt_of_ge (hR i)) (Coord ▸ Z)
  have Do:IsOpen H.outside:=HD.symm ▸ D
  have so : IsOpen (restTail R):=isOpen_lt continuous_const
    ((WithLp.linearEquiv 2 ℝ Spatial).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun i=>(axisRead i.succ).continuous)).norm
  let O:=H.outside∩C.toFun ⁻¹' restTail R
  have Oo:IsOpen O:=C.smooth.continuousOn.isOpen_inter_preimage Do so
  let L:ChartDiffeo (restTail R) O :=
    {toFun:=C.invFun
     invFun:=C.toFun
     mapsTo:=fun x X=>⟨C.mapsInv (Q X),by change C.toFun (C.invFun x)∈restTail R; rw [C.right_inv (Q X)]; exact X⟩
     mapsInv:=fun _ X=>X.2
     left_inv:=fun _ X=>C.right_inv (Q X)
     right_inv:=fun _ X=>C.left_inv X.1
     smooth:=C.inv_smooth.mono Q
     inv_smooth:=C.smooth.mono inter_subset_left}
  refine ⟨mp_actual_selected_end_reads_same_rest_normalization P H f J g T mark,R,RP,O,Oo,inter_subset_left,
    max H.R R,le_max_left _ _,?_,L,?_,?_⟩
  · intro x X
    have Hx:H.selectedEnd.R₀<‖x‖:=H.beyond_original_radius.trans ((le_max_left H.R R).trans_lt X)
    obtain ⟨w,W,F⟩:=mark x Hx
    let y:=P.mpActualOriginalNativeCartesianStationaryProduct (0,w)
    refine ⟨HD.symm ▸ (F.symm ▸ mem_range_self y),?_⟩
    change C.toFun (H.selectedEnd.ι x)∈restTail R
    rw [F,(C₀ y).1]
    have S₀ : spatialOf y.val=x:=by
      have L₀ : normMPNativeSpatialProjection y.val=WithLp.ofLp x:=
        (actual_mp_assemble_cartesian_reads_both_true_coordinates (0,w.val)).2.trans W
      exact congrArg (fun u:Spatial=>(WithLp.toLp 2 u:SpaceModel)) L₀
    change R<‖spatialOf y.val‖
    rw [S₀]
    exact (le_max_right H.R R).trans_lt X
  · intro x X
    let y:P.actualMPExteriorOpen:=⟨x,by
      change x∈(P.actualMPExteriorOpen:Set E)
      rw [←mp_actual_published_region_is_same_native_Cartesian_exterior]
      exact Q X⟩
    change mfderiv STModel STModel C.invFun x (eAxis 0)=(1:ℝ) • H.T (C.invFun x)
    rw [one_smul,show C.invFun x=f y from (C₀ y).2,T]
    exact C₁ y (eAxis 0)
  · intro ε Eps
    refine ⟨max R (K/ε),le_max_left _ _,?_⟩
    intro x X i j
    have X₀: x∈restTail R:=(le_max_left R (K/ε)).trans_lt X
    let y:P.actualMPExteriorOpen:=⟨x,by
      change x∈(P.actualMPExteriorOpen:Set E)
      rw [←mp_actual_published_region_is_same_native_Cartesian_exterior]
      exact Q X₀⟩
    have xp : 0<‖spatialOf x‖:=RP.trans X₀
    change ‖spatialOf x‖*|H.g (C.invFun x) (mfderiv STModel STModel C.invFun x (eAxis i))
      (mfderiv STModel STModel C.invFun x (eAxis j))-decayMonopole m x i j|<ε
    have M : H.g (C.invFun x) (mfderiv STModel STModel C.invFun x (eAxis i))
        (mfderiv STModel STModel C.invFun x (eAxis j))=chartB P.actualMPFullNativeMetric x (eAxis i) (eAxis j):=by
      refine Eq.trans ?_ (g y _ _)
      let U:E→L[ℝ]E:=mfderiv STModel STModel C.invFun x
      change H.g (C.invFun x) (U (eAxis i)) (U (eAxis j))=H.g (f y) (J y (eAxis i)) (J y (eAxis j))
      calc
        _=H.g (f y) (U (eAxis i)) (U (eAxis j)):=
          congrArg (fun a:M=>H.g a (U (eAxis i)) (U (eAxis j))) (C₀ y).2
        _=_:=congrArg₂ (fun a b:E=>H.g (f y) a b) (C₁ y (eAxis i)) (C₁ y (eAxis j))
    rw [M]
    rw [chartB_axes]
    have h := Mono x ((le_max_left r _).trans_lt X₀) i j
    have Bound := mul_le_mul_of_nonneg_left h xp.le
    rw [show ‖spatialOf x‖*(K/‖spatialOf x‖^2)=K/‖spatialOf x‖ by field_simp] at Bound
    exact Bound.trans_lt ((div_lt_iff₀ xp).mpr (by
      have h: K/ε<‖spatialOf x‖:=(le_max_right R (K/ε)).trans_lt X
      rw [mul_comm]
      exact (div_lt_iff₀ Eps).mp h))

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_selected_end_reads_same_rest_normalization
#print axioms EMClassification.MPCenters.mp_actual_same_original_selected_end_and_metric_pay_published_rest_mass
