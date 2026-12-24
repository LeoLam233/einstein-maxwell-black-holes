import TOD6_ACTUAL_HORIZON_SUPPORT_CONTACT_CONTRADICTION
import TOD6_HORIZON_AFFINE_OPEN_BALL_IMAGE_R2
import TOD6_ACTUAL_HORIZON_PAST_GRAPH_BALL_R4
import TOD6_ACTUAL_RECURRENT_BOUNDED_UPPER_GRAPH
import TOD6_ACTUAL_SUPPORT_LOCAL_WEAK_ZERO
import TOD6_ACTUAL_HORIZON_GRAPH_PAIR_SIGNS
import TOD6_ACTUAL_POSITIVE_TEST_R3

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- At a true recurrent future-horizon point in the actual ray
region, the original null-area distribution and original support
produce a genuine lower/upper pair on the same physical metric. -/
theorem actual_recurrent_distribution_support_pair_signs
    {x₀ : H.outside} (xFar : SpaceModel) (hFar : H.R < ‖xFar‖)
    {R : ℝ} {hR : H.R < R} (hs : H.GoodSphere R) (a₀ : ActualEndUnitSphere)
    (hU : IsOpen (H.rayRegion R))
    {p : M} (hp : p ∈ H.HplusClosed) (hpU : p ∈ H.rayRegion R)
    (hpI : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hSupp : p ∈ H.actualNullAreaSupport (chronoPast H.g H.timeDirection H.saturatedEnd) (H.rayRegion R))
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop)
    (hRec : Tendsto (fun n => H.flow.eval (τ n) p) atTop (𝓝 p)) :
    let e := extChartAt STModel p
    let z := e p
    ∃ L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel,
    ∃ b w : SpaceModel → ℝ, ∃ C : NNReal, LipschitzWith C b ∧ b 0 = 0 ∧
      ContDiffAt ℝ (1+1) w 0 ∧ w 0 = 0 ∧
      chartB (coordTensor H.g p) z (L (eAxis 0)) (L (eAxis 0)) < 0 ∧
      (∀ᶠ x in 𝓝 0, b x ≤ w x) ∧ (¬ b =ᶠ[𝓝 0] w) ∧
    ∃ r > 0, let G := nullFluxBoxMetric (coordTensor H.g p) z L
      ∀ ψ : SpaceModel → ℝ, ContDiff ℝ ∞ ψ →
        (∀ x, 0 ≤ ψ x) → tsupport ψ ⊆ ball 0 r →
        let flux := fun (a : SpaceModel → ℝ) x =>
          ∑ i : Fin 3, ((∑ j : Fin 3, horizonPhysicalGraphA G x i (a x) j*
              fderiv ℝ a x (nullAreaWrittenAxis j))+horizonPhysicalGraphC G x i (a x))*
            fderiv ℝ ψ x (nullAreaWrittenAxis i)
        (∫ x, flux b x) ≤ 0 ∧ (∫ x, flux w x) = 0 := by
  dsimp only
  let e := extChartAt STModel p
  let z := e p
  let P := chronoPast H.g H.timeDirection H.saturatedEnd
  have hPOpen : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨q,hq,hyq⟩
    exact mem_of_superset ((chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction q).mem_nhds hyq) (fun m hm => ⟨q,hq,hm⟩)
  obtain ⟨L,b,C,hLip,hb₀,⟨d,_,hB⟩,hT,hSide,O,hO,A,Ω,hΩ,h₀,U,V,K',U',V',T,hGram,hFull,
    j,hj,hj₀,hjZ,w,hwDef,hw,hwb,_,hbw⟩ :=
      H.actual_recurrent_horizon_bounded_parametrized_upper_graph xFar hFar hp hpI τ hτ hRec
  have hz : z ∈ O := by
    let P' := horizonScreenParameterCLM K' U' V'
    obtain ⟨hCenter,_,_⟩ := horizon_true_exp_immersion_at_center A P'
    have hExp := horizon_true_exp_parameter_in_region A (hFull 0 h₀).2.1
    change A.exp (z,P' 0) ∈ O at hExp
    change A.exp (z,P' 0) = z at hCenter
    rw [hCenter] at hExp
    exact hExp
  obtain ⟨δ,hδ,hUpper⟩ := H.actual_horizon_upper_graph_local_weak_zero p A hO hz L hT
    U V T K' U' V' hGram Ω hΩ h₀ j hj₀ hjZ
    (fun x hx => ⟨(hFull x hx).1,(hFull x hx).2.1,(hFull x hx).2.2.2⟩) hj
  obtain ⟨ρ,hρ,hMap,hPast,hV⟩ := H.actual_horizon_past_graph_ball hpI hU hpU L b hSide
  have hw₀ : w 0 = 0 := hwb.trans hb₀
  have hSep : ¬ b =ᶠ[𝓝 0] w := by
    intro hEq
    obtain ⟨U₀,hEqU,hOpen,hU₀⟩ := _root_.mem_nhds_iff.mp hEq
    let e₀ := extChartAt STModel p
    let F := L.toHomeomorph.trans (Homeomorph.addLeft z)
    let X := e₀.symm ∘ F
    have hProj : Tendsto nullAreaGraphProjection (𝓝 (0 : SpaceTimeModel)) (𝓝 (0 : SpaceModel)) := by
      have hc := nullAreaGraphProjection.continuous.continuousAt (x := (0 : SpaceTimeModel))
      simpa only [map_zero] using hc.tendsto
    have hN : ∀ᶠ y : SpaceTimeModel in 𝓝 0, nullAreaGraphProjection y ∈ U₀ ∩ ball 0 δ :=
      hProj.eventually ((hOpen.inter isOpen_ball).mem_nhds ⟨hU₀,mem_ball_self hδ⟩)
    obtain ⟨s,hs,hS⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hN
    let r := min ρ s
    have hr : 0 < r := lt_min hρ hs
    have hRρ : closedBall (0:SpaceTimeModel) r ⊆ closedBall 0 ρ :=
      closedBall_subset_closedBall (min_le_left _ _)
    have hRs : closedBall (0:SpaceTimeModel) (r/2) ⊆ closedBall 0 s :=
      closedBall_subset_closedBall ((half_le_self hr.le).trans (min_le_right _ _))
    have hBall : ball (0:SpaceTimeModel) (r/2) ⊆ closedBall 0 ρ :=
      ball_subset_closedBall.trans ((closedBall_subset_closedBall (half_le_self hr.le)).trans hRρ)
    let T₀ := X '' ball (0:SpaceTimeModel) (r/2)
    obtain ⟨hT₀,hpT₀⟩ := horizon_affine_open_ball_image p L (half_pos hr) (fun y hy => hMap y (hBall hy))
    apply H.actual_horizon_support_contradiction_of_graph_contact p z L hPOpen.measurableSet
      hT₀ hpT₀ ((image_mono hBall).trans hV) hSupp hr b w hLip hB hOpen hEqU
      (fun y hy => hMap y (hRρ hy)) (fun y hy => hPast y (hRρ hy))
      (image_mono ball_subset_closedBall)
    · intro x hx
      obtain ⟨y,hy,hey⟩ := hx
      rw [← hey]
      exact hS (hRs hy)
    · intro f hf hfs
      rw [hwDef]
      exact hUpper f hf hfs
  refine ⟨L,b,w,C,hLip,hb₀,hw,hw₀,hT,hbw,hSep,?_⟩
  apply H.actual_horizon_graph_pair_signs p z L hPOpen.measurableSet hρ hδ b w
    hLip.continuous.continuousAt hw.continuousAt hb₀ hw₀ hLip hB hMap hPast hV
  · intro φ hφ hφK hSV hφPos
    apply H.actualNullAreaDistribution_nonnegative_scaled P (V:=H.rayRegion R) _ hφ hφK hSV hφPos
    intro f hf hK hS hRng
    exact (H.actualNullAreaDistribution_limit_cap_of_sphere (x₀:=x₀) (hR:=hR) hs a₀
      hU hf hK hS hRng).1
  · intro f hf hfs
    rw [hwDef]
    exact hUpper f hf hfs

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_recurrent_distribution_support_pair_signs