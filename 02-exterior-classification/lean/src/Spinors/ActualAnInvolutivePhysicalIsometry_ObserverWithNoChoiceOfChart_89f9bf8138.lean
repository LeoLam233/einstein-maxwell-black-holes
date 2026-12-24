import integration_tod3.SpinActualReflectedMetricFacts
import integration_tod3.SpinActualRestrictedPhysicalLift
import integration_tod3.RestActualPhysicalVectorDivergenceProduction
import integration_tod3.SpinActualPhysicalScalarTransportResidual

/-! Transport just an ordinary original-half observer through the actual
metric reflection (or identity). The copied data live only on the other
open half and there is no continuation of an electrovac tensor or its
equations on the doubled seam. The native observer reads the same
original vector in every actual chart covering its source point. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 RestHarmonic SwitchedFlux
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9700000

variable {M : Type*} [TopologicalSpace M]

def actualNativeOriginalSpatialObserverOnTheChosenHalf
    (A : ActualSpatialMetricAtlas M) (ρ : M≃ₜ M)
    (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (V : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (p : M) (y : SpaceModel) : SpaceModel := by
  classical
  exact if h : ρ ((A.chart p).symm y)∈U then
    let x : U := ⟨ρ ((A.chart p).symm y),h⟩
    let T := A.chart p ∘ ρ ∘ (A.chart x.val).symm
    fderiv ℝ T (A.chart x.val x.val) (V.vector x ((A.restrictOpen U Uo).chart x x))
  else 0

theorem actual_native_observer_transports_the_one_original_vector_from_any_true_overlapping_room
    (A : ActualSpatialMetricAtlas M) (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ)
    (inv : ∀ x,ρ (ρ x)=x) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (V : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (p : M) (q : U) (y : SpaceModel) (yt : y∈(A.chart p).target)
    (u : ρ ((A.chart p).symm y)∈U) (qs : ρ ((A.chart p).symm y)∈(A.chart q.val).source) :
    let x : U := ⟨ρ ((A.chart p).symm y),u⟩
    let R := A.chart p ∘ ρ ∘ (A.chart q.val).symm
    actualNativeOriginalSpatialObserverOnTheChosenHalf A ρ U Uo V p y=
      fderiv ℝ R (A.chart q.val x.val) (V.vector q ((A.restrictOpen U Uo).chart q x)) := by
  classical
  intro X R
  let C := A.restrictOpen U Uo
  let e := A.chart X.val
  let k := A.chart q.val
  let z := e X.val
  let w := k X.val
  let T := A.transition X.val q.val
  let G := A.chart p ∘ ρ ∘ e.symm
  have xs : X.val∈e.source := A.memSource X.val
  have zt : z∈e.target := e.map_source xs
  have xp : ρ X.val∈(A.chart p).source := by
    change ρ (ρ ((A.chart p).symm y))∈(A.chart p).source
    rw [inv]
    exact (A.chart p).map_target yt
  have Tz : T z=w := A.transition_reads xs
  have loc : R ∘ T=ᶠ[𝓝 z] G := by
    apply (actual_spatialAtlas_local_written_overlap A X.val q.val X.val ⟨xs,qs⟩).mono
    intro a ha
    change A.chart p (ρ (k.symm (k (e.symm a))))=A.chart p (ρ (e.symm a))
    rw [k.left_inv ha.2.2]
  have Td : DifferentiableAt ℝ T z := A.transitionDiff X.val q.val X.val ⟨xs,qs⟩
  have Rd : DifferentiableAt ℝ R w := H.actual_written_regular q.val p X.val qs xp
  have chain : fderiv ℝ G z=(fderiv ℝ R w).comp (fderiv ℝ T z) := by
    rw [←loc.fderiv_eq,fderiv_comp _ (show DifferentiableAt ℝ R (T z) from Tz.symm ▸ Rd) Td,Tz]
  have xq : X∈(C.chart q).source := by
    change X∈(A.restrictOpenChart U Uo q).source
    rw [A.restrictOpenChart_source U Uo q]
    exact qs
  have read : C.chart X X=z := A.restrictOpenChart_apply U Uo X X
  have tG : C.transition X q=ᶠ[𝓝 z] T :=
    A.restrictOpen_transition_germ U Uo X q z (read ▸ (C.chart X).map_source (C.memSource X))
  have v := V.changes X q X ⟨C.memSource X,xq⟩
  change (fderiv ℝ (C.transition X q) (C.chart X X)) (V.vector X (C.chart X X))=_ at v
  rw [show actualNativeOriginalSpatialObserverOnTheChosenHalf A ρ U Uo V p y=
    fderiv ℝ G z (V.vector X (C.chart X X)) from by
      rw [actualNativeOriginalSpatialObserverOnTheChosenHalf,dite_eq_left u]]
  rw [chain,ContinuousLinearMap.comp_apply]
  rw [read,tG.fderiv_eq] at v
  rw [read,v]

theorem actual_native_transported_original_observer_is_smooth_on_the_chosen_open_half_only
    (A : ActualSpatialMetricAtlas M) (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ)
    (inv : ∀ x,ρ (ρ x)=x) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (V : RestActualSpatialDivergenceField (A.restrictOpen U Uo)) (p : M) :
    ContDiffOn ℝ ∞ (actualNativeOriginalSpatialObserverOnTheChosenHalf A ρ U Uo V p)
      (A.halfWrittenTarget (ρ ⁻¹' U) p) := by
  let C := A.restrictOpen U Uo
  let O := A.halfWrittenTarget (ρ ⁻¹' U) p
  have Oo : IsOpen O := A.halfWrittenTarget_open _ (Uo.preimage ρ.continuous) p
  intro y hy
  have yt : y∈(A.chart p).target := hy.1
  have u : ρ ((A.chart p).symm y)∈U := hy.2
  let q : U := ⟨ρ ((A.chart p).symm y),u⟩
  let T := A.chart q.val ∘ ρ ∘ (A.chart p).symm
  let R := A.chart p ∘ ρ ∘ (A.chart q.val).symm
  have sy : T y=A.chart q.val q.val := rfl
  have vv : T y=C.chart q q := (A.restrictOpenChart_apply U Uo q q).symm
  have hQ : T y∈(C.chart q).target := vv.symm ▸ (C.chart q).map_source (C.memSource q)
  have hT : y∈A.isometryWrittenOverlap ρ p q.val := ⟨yt,A.memSource q.val⟩
  have hR : T y∈A.isometryWrittenOverlap ρ q.val p := by
    rw [sy]
    refine ⟨(A.chart q.val).map_source (A.memSource q.val),?_⟩
    change ρ ((A.chart q.val).symm (A.chart q.val q.val))∈(A.chart p).source
    rw [(A.chart q.val).left_inv (A.memSource q.val)]
    change ρ (ρ ((A.chart p).symm y))∈(A.chart p).source
    rw [inv]
    exact (A.chart p).map_target yt
  have Tc : ContDiffAt ℝ ∞ T y := ((H.chartSmooth p q.val) y hT).contDiffAt
    ((A.isometryWrittenOverlap_open ρ p q.val).mem_nhds hT)
  have Rc : ContDiffAt ℝ ∞ (fderiv ℝ R) (T y) := by
    have S := (H.chartSmooth q.val p).fderiv_of_isOpen
      (A.isometryWrittenOverlap_open ρ q.val p) (by simp : ∞+1≤∞)
    exact (S (T y) hR).contDiffAt ((A.isometryWrittenOverlap_open ρ q.val p).mem_nhds hR)
  have Vc : ContDiffAt ℝ ∞ (V.vector q) (T y) :=
    ((V.smooth q) (T y) hQ).contDiffAt ((C.chart q).open_target.mem_nhds hQ)
  let X := fun a=>fderiv ℝ R (T a) (V.vector q (T a))
  have Xc : ContDiffAt ℝ ∞ X y :=
    (Rc.comp y Tc).clm_apply (Vc.comp y Tc)
  have eq : actualNativeOriginalSpatialObserverOnTheChosenHalf A ρ U Uo V p=ᶠ[𝓝 y] X := by
    filter_upwards [Oo.eventually_mem hy,(A.isometryWrittenOverlap_open ρ p q.val).eventually_mem hT]
      with a ha hb
    let W : U := ⟨ρ ((A.chart p).symm a),ha.2⟩
    have K := actual_native_observer_transports_the_one_original_vector_from_any_true_overlapping_room
      A ρ H inv U Uo V p q a ha.1 ha.2 hb.2
    have read : C.chart q W=T a := A.restrictOpenChart_apply U Uo q W
    change actualNativeOriginalSpatialObserverOnTheChosenHalf A ρ U Uo V p a=
      fderiv ℝ R (T a) (V.vector q (C.chart q W)) at K
    rw [read] at K
    exact K
  exact (Xc.congr_of_eventuallyEq eq).contDiffWithinAt

def actualOriginalNativeTransportEPlusOnTheChosenHalf
    (A : ActualSpatialMetricAtlas M) (ρ : M≃ₜ M) (U : Set M) (Uo : IsOpen U)
    [Nonempty U] (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (p : M) (y : SpaceModel) : Tangent :=
  (actualSpinCoframe (A.metric p y)).mulVec
    (actualNativeOriginalSpatialObserverOnTheChosenHalf A ρ U Uo E p y-
      (1/2:ℝ) • actualNativeOriginalSpatialObserverOnTheChosenHalf A ρ U Uo Z p y).ofLp

theorem actual_original_native_EPlus_has_continuous_slots_on_the_one_chosen_open_half
    (A : ActualSpatialMetricAtlas M) (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ)
    (inv : ∀ x,ρ (ρ x)=x) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo)) (p : M) (i : Ix3)
    (sy : ∀ y∈(A.chart p).target,∀ j k,A.metric p y j k=A.metric p y k j)
    (po : ∀ y∈(A.chart p).target,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v) :
    ContinuousOn (fun y=>actualOriginalNativeTransportEPlusOnTheChosenHalf A ρ U Uo E Z p y i)
      (A.halfWrittenTarget (ρ ⁻¹' U) p) := by
  let K := A.halfWrittenTarget (ρ ⁻¹' U) p
  have kt : K⊆(A.chart p).target := inter_subset_left
  have C := (actual_native_spin_frames_smooth (A.chart p).target (A.metric p) (A.metricSmooth p) sy po).1
  have EC := actual_native_transported_original_observer_is_smooth_on_the_chosen_open_half_only A ρ H inv U Uo E p
  have ZC := actual_native_transported_original_observer_is_smooth_on_the_chosen_open_half_only A ρ H inv U Uo Z p
  have VC := (EC.sub (ZC.const_smul (1/2:ℝ))).continuousOn
  have M' (j : Ix3) := (PiLp.continuous_apply 2 (fun _ : Ix3=>ℝ) j).comp_continuousOn VC
  unfold actualOriginalNativeTransportEPlusOnTheChosenHalf Matrix.mulVec dotProduct
  exact continuousOn_finsetSum _ (fun j _=>((C i j).continuousOn.mono kt).mul (M' j))

theorem actual_native_EPlus_in_the_chosen_half_uses_the_forward_image_of_the_single_original_vector
    (A : ActualSpatialMetricAtlas M) (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ)
    (inv : ∀ x,ρ (ρ x)=x) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (p : M) (q : U) (y : SpaceModel) (yt : y∈(A.chart p).target)
    (u : ρ ((A.chart p).symm y)∈U) (qs : ρ ((A.chart p).symm y)∈(A.chart q.val).source) :
    let x : U := ⟨ρ ((A.chart p).symm y),u⟩
    let T := A.chart p ∘ ρ ∘ (A.chart q.val).symm
    let z := A.chart q.val x.val
    let V := actualPhysicalTransportEPlusVector E Z q ((A.restrictOpen U Uo).chart q x)
    actualOriginalNativeTransportEPlusOnTheChosenHalf A ρ U Uo E Z p y=
      (actualSpinCoframe (A.metric p y)).mulVec (fderiv ℝ T z V).ofLp := by
  intro x T z V
  unfold actualOriginalNativeTransportEPlusOnTheChosenHalf
  rw [actual_native_observer_transports_the_one_original_vector_from_any_true_overlapping_room A ρ H inv U Uo E p q y yt u qs,
    actual_native_observer_transports_the_one_original_vector_from_any_true_overlapping_room A ρ H inv U Uo Z p q y yt u qs]
  change _=(actualSpinCoframe (A.metric p y)).mulVec
    (fderiv ℝ T z (E.vector q ((A.restrictOpen U Uo).chart q x)-
      (1/2:ℝ) • Z.vector q ((A.restrictOpen U Uo).chart q x))).ofLp
  rw [map_sub,map_smul]

#print axioms actual_native_observer_transports_the_one_original_vector_from_any_true_overlapping_room
#print axioms actual_native_transported_original_observer_is_smooth_on_the_chosen_open_half_only
#print axioms actual_original_native_EPlus_has_continuous_slots_on_the_one_chosen_open_half
#print axioms actual_native_EPlus_in_the_chosen_half_uses_the_forward_image_of_the_single_original_vector
end
end EMClassification.Tod3.SpinClifford

namespace EMClassification.Tod3.SpinEnd
open SpinClifford Tod4
open scoped ContDiff
noncomputable section
set_option autoImplicit false

theorem actual_identity_spatial_isometry_from_its_own_smooth_metric_transitions
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M)
    (smooth : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q)) :
    ActualNativeSpatialIsometry A (Homeomorph.refl M) where
  chartSmooth := fun p q=>by
    change ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q)
    exact smooth p q
  chartMetric := fun p q x hp hq=>A.metricTransition p q x ⟨hp,hq⟩

#print axioms actual_identity_spatial_isometry_from_its_own_smooth_metric_transitions
end
end EMClassification.Tod3.SpinEnd
