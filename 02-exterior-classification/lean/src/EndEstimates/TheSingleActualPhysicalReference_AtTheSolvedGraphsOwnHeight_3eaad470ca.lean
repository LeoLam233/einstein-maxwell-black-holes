import C30RSeatSpin.OriginalPhysicalOneFixedTrueOriginalClockExtendsAcrossEveryActualCofinalFillingWithTheSameNativeTensorAndDerivativeReserveR5
import C30RSeatSpin.OriginalPhysicalTheReceivedActualPressureAndSignedClockOpenTheirOwnLocalWeightedRoomAtTheSameCofinalPointR2
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

/-- Choose one physical reference height on the unchanged compact, before any
chart that pays one of the individual estimates. For *each* genuine filling,
a single smooth padded height serves the entire compact. The genuine
original price at the height of the actual registered solution and the
signed original time derivative suffice for the real local maximum room;
no pressure or room of the padded function, nor any comparison atlas shared
outside the retained open pages, is an additional datum. -/
theorem c30rTod6_the_one_true_original_reference_germ_on_a_compact_pays_each_different_filling_its_genuine_registered_moving_weight_room_at_the_actual_height
    {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [PreconnectedSpace B] [Nonempty B] [ChartedSpace SpaceModel X] [ChartedSpace SpaceModel B]
    [IsManifold CutModel ∞ X] [IsManifold CutModel ∞ B]
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (T : C30RTod5PhysicalFutureAffineColumn A F s)
    (P : OpenPartialHomeomorph X B) (Pi : ContMDiffOn CutModel CutModel ∞ P.symm P.target)
    (K V : Set X) (kc : IsCompact K) (vo : IsOpen V) (kv : K ⊆ V) (vp : V ⊆ P.source)
    (w : X → ℝ) (ws : ContMDiffOn CutModel RModel ∞ w V)
    (ac : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (u : B → ℝ) (uc : ∀ p, ContDiffOn ℝ 2 (u ∘ (A.chart p).symm) (A.chart p).target)
    (pos : (F.nativeSharp s).pressureAdmissible 0 u) :
    ∃ b : B → ℝ, ContMDiff CutModel RModel ∞ b ∧
      (∀ q∈K, b =ᶠ[𝓝 (P q)] w ∘ P.symm) ∧
      ∀ q∈K,∀ (E : OpenPartialHomeomorph X SpaceModel) (k:B),q∈E.source →
      ∀ G : Cov2,
      (∀ x∈V,x∈E.source→P x∈(A.chart k).source ∧ A.chart k (P x)=E x ∧
        ∀ t : ℝ,(F.nativeSharp s).metricAt 0 k (actualAxisRepack.symm (t,E x)) =
          G (actualAxisRepack.symm (t,E x))) →
      ∀ c a a' C L : ℝ,
      let y:= E q
      let θ:= c30rTod5TrueComparisonClock (w ∘ E.symm) c
      0 < fderiv ℝ θ (actualFillingNativeADMRead k y) (actualAxisRepack.symm (1,T.v k y)) →
      C30RLead14OriginalWeightedReserve G θ (actualAxisRepack.symm (u (P q),y)) a a' C L →
      C30RTod2SameActualCofinalWeightedReceivingRoom A F s T u b c a a' C L (P q) := by
  obtain ⟨b,bc,near⟩ := c30rTod2_the_same_fixed_physical_height_pads_smoothly_on_each_actual_retained_positive_page
    P Pi K V kc vo kv vp w ws
  refine ⟨b,bc,near,?_⟩
  intro q qK E k qe G same c a a' C L y θ hand price
  let E' := A.chart k
  let G' := (F.nativeSharp s).metricAt 0 k
  let θ' := c30rTod5TrueComparisonClock (b ∘ E'.symm) c
  have xread := same q (kv qK) qe
  have ey : E'.symm y = P q :=
    (congrArg E'.symm xread.2.1.symm).trans (E'.left_inv xread.1)
  obtain ⟨W,wo,yw,_,We,sameB,priced⟩ :=
    c30rTod2_the_actual_positive_page_and_its_padded_comparison_clock_keep_one_literal_written_reserve_at_every_true_height
      P E E' V vo vp q (kv qK) qe G G' w b c (near q qK) same
  let z₀ := actualFillingNativeADMRead k y
  have zsp : (actualAxisRepack z₀).2 = y := by
    simp only [z₀,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  let O : Set SpaceTimeModel := (fun z : SpaceTimeModel => (actualAxisRepack z).2) ⁻¹' W
  have oo : IsOpen O := wo.preimage (continuous_snd.comp actualAxisRepack.continuous)
  have zd : z₀ ∈ O := by
    change (actualAxisRepack z₀).2 ∈ W
    rw [zsp]; exact yw
  have clocks : θ' =ᶠ[𝓝 z₀] θ := by
    filter_upwards [oo.mem_nhds zd] with z hz
    change axisRead 0 z - (b ∘ E'.symm) (actualAxisRepack z).2 + c =
      axisRead 0 z - (w ∘ E.symm) (actualAxisRepack z).2 + c
    rw [sameB hz]
  have hand' : 0 < fderiv ℝ θ' z₀ (actualAxisRepack.symm (1,T.v k y)) := by
    rw [clocks.fderiv_eq]; exact hand
  have pc := (priced y yw (u (P q)) a a' C L price).1
  have native : C30RLead14OriginalWeightedReserve G' θ'
      (actualGraphTiltedRepackImmersion (u ∘ E'.symm) y) a a' C L := by
    change C30RLead14OriginalWeightedReserve G' θ'
      (actualAxisRepack.symm (u (E'.symm y),y)) a a' C L
    rw [ey]; exact pc
  have bs (p:B) : ContDiffOn ℝ 2 (b ∘ (A.chart p).symm) (A.chart p).target :=
    (contMDiffOn_iff_contDiffOn.mp (bc.comp_contMDiffOn (ac p))).of_le (by simp)
  exact ey ▸ c30rTod2_the_received_positive_pressure_reserve_and_signed_clock_open_their_own_actual_cofinal_weight_room
    A F s T u b uc bs pos k y (We yw) c a a' C L hand' native
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_one_true_original_reference_germ_on_a_compact_pays_each_different_filling_its_genuine_registered_moving_weight_room_at_the_actual_height
