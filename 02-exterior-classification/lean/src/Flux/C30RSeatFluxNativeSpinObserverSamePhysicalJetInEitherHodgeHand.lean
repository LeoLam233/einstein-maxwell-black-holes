import _native_ldh_flux_15.C30RSeatFluxLiteralHarmonicObserverEitherHodgeHand
import integration_tod3.SpinActualOuterRankOneMixedHeightJet

/-! The actual Hodge-positive atlas may use the specified spatial
axis reflection of its old harmonic chart. The conformal metric
and its *true* first-jet price transfer isometrically; the Maxwell
form and the time direction are not reflected in the spacetime. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 Recovery ChartCovariance SpinClifford PairedGeometry SpinEnd RestHarmonic
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

theorem actual_ADM_observer_diagonal_sign_is_a_radius_preserving_involution_with_the_same_real_axis_columns
    (R : SpaceModel≃L[ℝ]SpaceModel) (ε : Ix3→ℝ)
    (sgn : ∀ i, ε i=1 ∨ ε i= -1) (coords : ∀ y i, R y i=ε i*y i) :
    (∀ y, ‖R y‖=‖y‖) ∧ (∀ y, R (R y)=y) ∧
      (∀ i, R (endUnitAxis i)=ε i • endUnitAxis i) ∧
      actualSpatialTransferMatrix R.toContinuousLinearMap=Matrix.diagonal ε := by
  have est (y:SpaceModel) : ‖R y‖^2=‖y‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [coords]
    rcases sgn i with h|h <;> rw [h] <;> ring
  have invol (y:SpaceModel) : R (R y)=y := by
    apply PiLp.ext
    intro i
    rw [coords,coords]
    rcases sgn i with h|h <;> rw [h] <;> ring
  have axis (i:Ix3) : R (endUnitAxis i)=ε i • endUnitAxis i := by
    apply PiLp.ext
    intro j
    rw [coords]
    change ε j*(if i=j then (1:ℝ) else 0)=ε i*(if i=j then 1 else 0)
    by_cases h : i=j
    · subst j; simp
    · simp [h]
  refine ⟨fun y=>by nlinarith only [est y,norm_nonneg (R y),norm_nonneg y],invol,axis,?_⟩
  ext i j
  rw [actual_spatial_transfer_axis]
  change R (endUnitAxis j) i=_
  rw [axis]
  change ε j*(if j=i then (1:ℝ) else 0)=(Matrix.diagonal ε) i j
  by_cases h:i=j
  · subst i; simp
  · simp [Matrix.diagonal_apply_ne _ h,h,Ne.symm h]

private theorem native_double_pi_norm_unchanged_under_equal_real_slot_absolute_values
    (a b : SpinMetricSlots) (h : ∀ i j, |a i j|=|b i j|) : ‖a‖=‖b‖ := by
  have price (x y : SpinMetricSlots) (eq : ∀ i j, |x i j|=|y i j|) : ‖x‖≤‖y‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro j
    rw [Real.norm_eq_abs,eq]
    simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm (f:=(y i : Tangent)) j).trans (norm_le_pi_norm (f:=y) i)
  exact le_antisymm (price a b h) (price b a (fun i j=>(h i j).symm))

theorem actual_native_cartesian_sign_transport_preserves_the_entire_conformal_metric_axis_jet_price
    (R : SpaceModel≃L[ℝ]SpaceModel) (ε : Ix3→ℝ)
    (sgn : ∀ i, ε i=1 ∨ ε i= -1) (coords : ∀ y i, R y i=ε i*y i)
    (g h : SpatialCov2) (L : SpaceModel→ℝ) (z : SpaceModel)
    (same : ∀i j, (fun y=>h y i j)=ᶠ[𝓝 z](fun y=>ε i*ε j*g (R y) i j))
    (gd : ∀i j, DifferentiableAt ℝ (fun y=>nativeSpinConformalMetric g L y i j) (R z)) :
    actualNativeMetricAxisJetCost (nativeSpinConformalMetric h (L∘R)) z =
      actualNativeMetricAxisJetCost (nativeSpinConformalMetric g L) (R z) := by
  let G := nativeSpinConformalMetric g L
  let H := nativeSpinConformalMetric h (L∘R)
  have axes := (actual_ADM_observer_diagonal_sign_is_a_radius_preserving_involution_with_the_same_real_axis_columns R ε sgn coords).2.2.1
  have T (i j:Ix3) : (fun y=>H y i j)=ᶠ[𝓝 z](fun y=> (ε i*ε j)*G (R y) i j) :=
    (same i j).mono (fun y hy=>by
      change (L (R y))^2*h y i j=(ε i*ε j)*((L (R y))^2*g (R y) i j)
      rw [show h y i j=ε i*ε j*g (R y) i j from hy]
      ring)
  have D (i j:Ix3) : HasFDerivAt (fun y=>H y i j)
      ((ε i*ε j) • ((fderiv ℝ (fun y=>G y i j) (R z)).comp R.toContinuousLinearMap)) z := by
    exact (((gd i j).hasFDerivAt.comp z R.toContinuousLinearMap.hasFDerivAt).const_mul (ε i*ε j)).congr_of_eventuallyEq (T i j)
  have J₁ : DifferentiableAt ℝ (fun y i j=>H y i j) z :=
    differentiableAt_pi.mpr (fun i=>differentiableAt_pi.mpr (fun j=>(D i j).differentiableAt))
  have J₂ : DifferentiableAt ℝ (fun y i j=>G y i j) (R z) :=
    differentiableAt_pi.mpr (fun i=>differentiableAt_pi.mpr (gd i))
  have read (z₀:SpaceModel) (B:SpatialCov2)
      (hd:DifferentiableAt ℝ (fun y i j=>B y i j) z₀) (i j k:Ix3) :
      (fderiv ℝ (fun y i j=>B y i j) z₀ (endUnitAxis k)) i j =
        fderiv ℝ (fun y=>B y i j) z₀ (endUnitAxis k) := by
    let P := actualSpinMetricSlotCLM i j
    have E := (P.hasFDerivAt.comp z₀ hd.hasFDerivAt).fderiv
    change fderiv ℝ (fun y=>B y i j) z₀=P.comp (fderiv ℝ (fun y i j=>B y i j) z₀) at E
    rw [E]
    rfl
  unfold actualNativeMetricAxisJetCost
  apply Finset.sum_congr rfl
  intro k _
  apply native_double_pi_norm_unchanged_under_equal_real_slot_absolute_values
  intro i j
  rw [read z H J₁ i j k,read (R z) G J₂ i j k,(D i j).fderiv]
  change |(ε i*ε j)*((fderiv ℝ (fun y=>G y i j) (R z)) (R (endUnitAxis k)))|=_
  rw [axes k,map_smul,smul_eq_mul]
  have absS (l : Ix3) : |ε l|=1 := by rcases sgn l with e|e <;> rw [e] <;> norm_num
  simp only [abs_mul,absS,one_mul]

variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}
variable {t R₀:M→ℝ} {E Z:RestActualSpatialDivergenceField A}

theorem actual_own_ADM_spin_observer_in_either_hodge_hand_uses_the_same_physical_gram_from_the_literal_harmonic_chart_by_one_radius_preserving_sign
    (G : ActualUnreflectedPhysicalPairedGeometry t R₀ E Z)
    (k : OpenPartialHomeomorph M SpaceModel) (a : M)
    (view : A.chart a=k ∨ A.chart a=knActualReflectedPhysicalOrbitChart k)
    (hs : ∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (hp : ∀p y,y∈(A.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v) :
    ∃ (R : SpaceModel≃L[ℝ]SpaceModel) (ε:Ix3→ℝ),
      (∀ i,ε i=1 ∨ ε i= -1) ∧ (∀ y i,R y i=ε i*y i) ∧ (∀ y, ‖R y‖=‖y‖) ∧
      k.source⊆(A.chart a).source ∧ (∀ q∈k.source,A.chart a q=R (k q)) ∧
      ∀ z : SpaceModel, R z∈k.target → ∀i j,
        A.metric a z i j=ε i*ε j*originalSelectedHarmonicMetric A k (R z) i j := by
  have prep :
      ∃ (R : SpaceModel≃L[ℝ]SpaceModel) (ε:Ix3→ℝ),
        (∀ i,ε i=1 ∨ ε i= -1) ∧ (∀ y i,R y i=ε i*y i) ∧
        k.source⊆(A.chart a).source ∧ (∀ q∈k.source,A.chart a q=R (k q)) := by
    rcases view with v|v
    · refine ⟨ContinuousLinearEquiv.refl ℝ SpaceModel,(fun _=>1),fun _=>Or.inl rfl,?_,?_,?_⟩
      · intro y i; simp
      · rw [v]
      · intro q _;rw [v];rfl
    · let R:=knActualSpatialDomainSignFlip
      let ε:=fun i:Ix3=>spatialAxisSign i.succ
      refine ⟨R,ε,fun i=>by dsimp [ε,spatialAxisSign];split <;> simp,fun y i=>rfl,?_,?_⟩
      · rw [v]
        exact fun q qk=>⟨qk,mem_univ _⟩
      · intro q _;rw [v];rfl
  obtain ⟨R,ε,sign,coords,dom,reading⟩ := prep
  obtain ⟨norm,invol,_,B⟩ :=
    actual_ADM_observer_diagonal_sign_is_a_radius_preserving_involution_with_the_same_real_axis_columns R ε sign coords
  refine ⟨R,ε,sign,coords,norm,dom,reading,fun z hz i j=>?_⟩
  have h := (the_same_actual_Gauss_current_and_metric_read_in_the_literal_original_harmonic_observer_regardless_of_its_Hodge_hand
    G k a R dom reading (R z) hz hs hp).1
  rw [B,invol,Matrix.diagonal_transpose] at h
  have hij := congrFun (congrFun h i) j
  change originalSelectedHarmonicMetric A k (R z) i j=
    (Matrix.diagonal ε * A.metric a z * Matrix.diagonal ε) i j at hij
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at hij
  change originalSelectedHarmonicMetric A k (R z) i j=
    ε i*A.metric a z i j*ε j at hij
  rw [hij]
  rcases sign i with ii|ii <;> rcases sign j with jj|jj <;> rw [ii,jj] <;> ring


theorem actual_native_ADM_sign_leaves_both_the_true_conformal_limit_and_weighted_seed_price_unchanged
    {I : Type*} {l : Filter I} (x : I→SpaceModel) (s : I→ℝ)
    (R : SpaceModel≃L[ℝ]SpaceModel) (ε : Ix3→ℝ)
    (sgn : ∀i, ε i=1 ∨ ε i= -1) (coords : ∀y i,R y i=ε i*y i)
    (g h : SpatialCov2) (L : SpaceModel→ℝ) (B : ℝ)
    (same : ∀ᶠ j in l,∀i k,
      (fun y=>h y i k)=ᶠ[𝓝 (x j)](fun y=>ε i*ε k*g (R y) i k))
    (gd : ∀ᶠ j in l,∀i k,DifferentiableAt ℝ (fun y=>nativeSpinConformalMetric g L y i k) (R (x j)))
    (flat : Tendsto (fun j i k=>nativeSpinConformalMetric g L (R (x j)) i k) l (𝓝 actualSpinIdentitySlots))
    (priced : ∀ᶠ j in l,(L (R (x j)))^2*actualNativeMetricAxisJetCost (nativeSpinConformalMetric g L) (R (x j))≤
      B*Real.exp (-(1/3:ℝ)*s j)) :
    Tendsto (fun j i k=>nativeSpinConformalMetric h (L∘R) (x j) i k) l (𝓝 actualSpinIdentitySlots) ∧
    ∀ᶠ j in l,((L∘R) (x j))^2*actualNativeMetricAxisJetCost (nativeSpinConformalMetric h (L∘R)) (x j)≤
      B*Real.exp (-(1/3:ℝ)*s j) := by
  constructor
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro k
    have F := ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp flat) i)) k).const_mul (ε i*ε k)
    have M : ε i*ε k*actualSpinIdentitySlots i k=actualSpinIdentitySlots i k := by
      by_cases e : i=k
      · subst k
        rcases sgn i with a|a <;> simp [a]
      · change ε i*ε k*(1:SpinRealMatrix) i k=(1:SpinRealMatrix) i k
        rw [Matrix.one_apply,if_neg e,mul_zero]
    rw [M] at F
    apply F.congr'
    filter_upwards [same] with j H
    have P := (H i k).self_of_nhds
    change ε i*ε k*((L (R (x j)))^2*g (R (x j)) i k)=
      (L (R (x j)))^2*h (x j) i k
    rw [show h (x j) i k=ε i*ε k*g (R (x j)) i k from P]
    ring
  · filter_upwards [same,gd,priced] with j H D P
    rw [actual_native_cartesian_sign_transport_preserves_the_entire_conformal_metric_axis_jet_price
      R ε sgn coords g h L (x j) H D]
    exact P

#print axioms actual_ADM_observer_diagonal_sign_is_a_radius_preserving_involution_with_the_same_real_axis_columns
#print axioms actual_native_cartesian_sign_transport_preserves_the_entire_conformal_metric_axis_jet_price
#print axioms actual_own_ADM_spin_observer_in_either_hodge_hand_uses_the_same_physical_gram_from_the_literal_harmonic_chart_by_one_radius_preserving_sign
#print axioms actual_native_ADM_sign_leaves_both_the_true_conformal_limit_and_weighted_seed_price_unchanged
end
end EMClassification.Tod3.C30RSeatFlux
