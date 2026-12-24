import C30RSeatSpin.OriginalPhysicalTheActualFixedAlphaAmbientRechartTransportsItsOwnOriginalKillingAndErnstRankMetricR2
import C30RSeatSpin.OriginalPhysicalTheFixedAlphaAmbientRechartPaysTheTwoMetricJetsFromItsOwnCompactOriginalFieldRoomsR5
import C30RSeatSpin.OriginalPhysicalTheSameClockFreeFourDimensionalLimitStaysLorentzianInTheActualFixedAlphaChartR5

/-! The metric whose two derivatives are controlled and the metric whose
limit is Lorentzian are literally the same original tensor in the
actual fixed-alpha coordinates. The normalized stationary column is
transported by the inverse of the same angle map. The primitive values
are evaluated at the same original events; no additional primed
metric, lapse or electromagnetic phase is supplied. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic Recovery StationaryRicci ChartCovariance StationaryTransform
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "X" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

set_option maxHeartbeats 9000000 in
theorem the_original_physical_fixed_alpha_metric_has_the_same_uniform_two_jets_and_lorentzian_limit_from_its_unchanged_ADM_primitives
    {I : Type*} (l : Filter I)
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    (K O V : Set X) (Kc : IsCompact K) (sub : K⊆O) (Oo : IsOpen O) (Vo : IsOpen V)
    (f back : X→X) (fs : ContDiffOn ℝ ∞ f O) (bs : ContDiffOn ℝ ∞ back V)
    (map : MapsTo f O V) (bmap : MapsTo back V O)
    (left : LeftInvOn back f O) (right : LeftInvOn f back V)
    (oldWrite : I→X→M) (oldT : I→X→X)
    (ws : ∀n,ContMDiffOn NativeSpaceTimeModel STModel ∞ (oldWrite n) V)
    (tr : ∀n,∀z∈V,mfderiv NativeSpaceTimeModel STModel (oldWrite n) z (oldT n z)=D.a⁻¹ • H.T (oldWrite n z))
    (r₀ : X→OriginalEndRankPrimitiveTuple) (rc : ContinuousOn r₀ (f '' K))
    (lor : ∀x∈f '' K,(r₀ x).1.transpose=(r₀ x).1 ∧ (r₀ x).1.det<0 ∧
      0<actualOriginalAmbientRankGap (r₀ x) ∧ (r₀ x).2.2≠0) :
    let U := fun n z=>(1-knActualRawPhysicalMarkedErnst H D (oldWrite n z))/2
    let G := fun n=>restMassActualNativeSpacetimeTensorPull (oldWrite n) H.g
    let r := fun n z=>(G n z,oldT n z,U n z)
    let old := fun n=>actualOriginalEndClockFreeWrittenAmbient (G n) (oldT n) (U n)
    let write := fun n=>oldWrite n ∘ f
    let t := fun n z=>fderiv ℝ back (f z) (oldT n (f z))
    let A := fun n=>actualOriginalEndClockFreeWrittenAmbient (restMassActualNativeSpacetimeTensorPull (write n) H.g) (t n) (U n ∘ f)
    let A₀ := actualCoordinatePull f (actualOriginalAmbientRankPrimitives ∘ r₀)
    TendstoUniformlyOn r r₀ l (f '' K) →
    (∀n,∀i j,ContDiffOn ℝ ∞ (fun z=>old n z i j) V) →
    (∃B≥0,∀n,∀z∈f '' K,∀i j,let u:=fun w=>old n w i j;
        |u z|≤B ∧ ‖fderiv ℝ u z‖≤B ∧ ‖fderiv ℝ (fderiv ℝ u) z‖≤B) →
    (∀n,∀z∈O,mfderiv NativeSpaceTimeModel STModel (write n) z (t n z)=D.a⁻¹ • H.T (write n z)) ∧
    (∀n i j,ContDiffOn ℝ ∞ (fun z=>A n z i j) O) ∧
    ContinuousOn A₀ K ∧ (∀z∈K,(A₀ z).det<0) ∧ TendstoUniformlyOn A A₀ l K ∧
    ∃B≥0,∀n,∀z∈K,∀i j,let u:=fun w=>A n w i j;
      |u z|≤B ∧ ‖fderiv ℝ u z‖≤B ∧ ‖fderiv ℝ (fderiv ℝ u) z‖≤B := by
  intro U G r old write t A A₀ rcLim oldSmooth price₀
  have sameG (n : I) : actualOriginalAmbientRankPrimitives ∘ r n=old n := by
    funext z
    ext i j
    change nativeOriginalEndCylinderRankForm (chartB (fun _=>G n z) 0) (oldT n z)
      (Complex.normSq (U n z)) (eAxis i) (eAxis j)=
      nativeOriginalEndCylinderRankForm (chartB (G n) z) (oldT n z)
        (Complex.normSq (U n z)) (eAxis i) (eAxis j)
    rfl
  let P := fun n=>actualCoordinatePull f (old n)
  have geom (n : I) :
      (∀z∈O,mfderiv NativeSpaceTimeModel STModel (write n) z (t n z)=D.a⁻¹ • H.T (write n z)) ∧
      EqOn (A n) (P n) O ∧
      ∀i j,ContDiffOn ℝ ∞ (fun z=>A n z i j) O := by
    obtain ⟨vel,eq,a⟩ := the_same_true_inverse_native_phase_change_transports_the_original_Killing_column_and_the_clock_free_rank_metric_on_its_own_room
      D (oldWrite n) (oldT n) f back O V Vo fs Oo bs map bmap left right (ws n) (tr n)
    exact ⟨vel,eq,a (oldSmooth n)⟩
  obtain ⟨Ac,Aneg,lim⟩ :=
    the_original_fixed_alpha_ambient_limit_is_the_same_uniform_Lorentzian_rank_limit_after_the_actual_inverse_phase_change
      K O V Kc Oo Vo sub f back fs bs map left l r r₀ rc rcLim lor
  have limP : TendstoUniformlyOn P A₀ l K := by
    simpa only [sameG,P] using lim
  have limA : TendstoUniformlyOn A A₀ l K := by
    intro E Eu
    filter_upwards [limP E Eu] with n ready z hz
    rw [(geom n).2.1 (sub hz)]
    exact ready z hz
  obtain ⟨B,Bn,Bp⟩ := price₀
  have read (n : I) : MapsTo f K V := fun _ h=>map (sub h)
  have price : ∀n,∀x∈K,∀i j,let u:=fun z=>old n z i j;
      |u (f x)|≤B ∧ ‖fderiv ℝ u (f x)‖≤B ∧ ‖fderiv ℝ (fderiv ℝ u) (f x)‖≤B :=
    fun n x hx=>Bp n (f x) ⟨x,hx,rfl⟩
  obtain ⟨C,Cn,pull⟩ := the_same_fixed_native_phase_rechart_carries_uniform_true_two_jet_prices_into_the_actual_pulled_ambient_matrix
    K O Kc Oo sub f fs old (fun _=>V) (fun _=>Vo) read oldSmooth B Bn price
  refine ⟨fun n=>(geom n).1,fun n=>(geom n).2.2,Ac,Aneg,limA,C,Cn,?_⟩
  intro n z hz i j
  obtain ⟨W,Wo,KW,_,_,jets⟩:=pull n
  let a := fun z=>A n z i j
  let b := fun z=>P n z i j
  have E (x : X) (hx : x∈O) : a=ᶠ[𝓝 x] b :=
    (Oo.eventually_mem hx).mono (fun z h=>congrArg (fun g : Mat=>g i j) ((geom n).2.1 h))
  have Dg : fderiv ℝ a=ᶠ[𝓝 z] fderiv ℝ b :=
    (Oo.eventually_mem (sub hz)).mono (fun x hx=>(E x hx).fderiv_eq)
  change |a z|≤C ∧ ‖fderiv ℝ a z‖≤C ∧ ‖fderiv ℝ (fderiv ℝ a) z‖≤C
  rw [(E z (sub hz)).eq_of_nhds,(E z (sub hz)).fderiv_eq,Dg.fderiv_eq]
  exact jets z hz i j

#print axioms the_original_physical_fixed_alpha_metric_has_the_same_uniform_two_jets_and_lorentzian_limit_from_its_unchanged_ADM_primitives
end
end EMClassification.Tod3.C30RSeatFlux
