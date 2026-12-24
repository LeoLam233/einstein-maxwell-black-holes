import TOD6_OTHER_END_ACTUAL_THE_FIRST_ACTUAL_TANGENT_SCREEN_EXPONENTIAL_STAYS_ON_THE_VISIBLE_PHYSICAL_HORIZON_AND_INSIDE_THE_ORIGINAL_GRAPH_BUFFERS_R2
import TOD6_OTHER_END_ACTUAL_PHYSICAL_ORTHOGONAL_SCREEN_VECTORS_ARE_TRUE_GRAPH_TANGENTS_AT_EVERY_MOVING_HORIZON_CENTER_IN_A_SINGLE_ORIGINAL_ROOM_R2
import TOD6_OTHER_END_ACTUAL_THE_SAME_RECONSTRUCTED_WRITTEN_SCREEN_PHASE_IS_THE_PRESCRIBED_PHYSICAL_PAIR_OF_ORIGINAL_SCREEN_VECTORS_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_COMMON_LAUNCH_RADIUS_R2
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The first disk is the true joint exponential of the two chosen physical
screen vectors.  Its uniform positive radius is obtained from local geodesic
existence in the original totally geodesic ordinary sheet and compactness
of the moving original frame. No tangent-chart parameter, separate disk image,
or old Λ label on the displaced points is assumed. -/
theorem ClassificationInput.other_end_actual_native_first_screen_disk_has_one_uniform_radius_on_the_real_original_visible_sheet
    (H:ClassificationInput (M:=M) (S:=S))
    {P:Type*} [TopologicalSpace P] [CompactSpace P]
    (b:P→M) (hb:Continuous b) (k U W:(y:P)→TVec (b y))
    (hH:∀ y, b y∈H.HplusClosed ∧ b y∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (hSlots:∀ y, H.g (b y) (k y) (k y)=0 ∧ H.g (b y) (k y) (H.timeDirection (b y))≠0 ∧
      H.g (b y) (k y) (U y)=0 ∧ H.g (b y) (k y) (W y)=0)
    (hRead:∀ y, ContinuousAt (fun t => chartForward (b y) (b t) (U t)) y ∧
      ContinuousAt (fun t => chartForward (b y) (b t) (W t)) y)
    (γ:P→ℝ→M) (hγ:∀ y, γ y 0=b y ∧ ContinuousAt (γ y) 0 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), γ y s∈H.HplusClosed) ∧
      ∀ p:M, b y∈(extChartAt STModel p).source →
        HasDerivAt (fun s => (extChartAt STModel p) (γ y s)) (chartForward p (b y) (k y)) 0) :
    ∃ ε>0, ∀ β:ℝ×ℝ, ‖β‖<ε → ∀ y:P,
      let q := H.actualExpBase (b y,β.1 • U y+β.2 • W y)
      q∈H.HplusClosed ∧ q∈chronoFuture H.g H.timeDirection H.saturatedEnd := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let Good := fun z:(ℝ×ℝ)×P => let s := H.actualExpBase (b z.2,z.1.1 • U z.2+z.1.2 • W z.2)
    s∈H.HplusClosed ∧ s∈chronoFuture H.g H.timeDirection H.saturatedEnd
  let Ω := {z:(ℝ×ℝ)×P | Good z}
  have hAxis (x:P) : ((0:ℝ×ℝ),x)∈interior Ω := by
    let p := b x
    let e := extChartAt STModel p
    let o := e p
    have hpx : p∈e.source := mem_extChartAt_source p
    obtain ⟨V,_,_,D,hD⟩ := H.original_future_horizon_smooth_physical_rigidity (hH x).1 (hH x).2
    let X := fun a:SpaceModel => fluxBoxFrame 1 (by norm_num) (D.b a,a)
    let Z := fun y:P => D.L.symm (e (b y)-o)
    let σ := fun y:P => nullAreaGraphProjection (Z y)
    let w := fun (B:(t:P)→TVec (b t)) (y:P) => nullAreaGraphProjection (D.L.symm (chartForward p (b y) (B y)))
    let φ := fun z:(ℝ×ℝ)×P => (σ z.2,z.1.1 • w U z.2+z.1.2 • w W z.2)
    have hZ0 : Z x=0 := by change D.L.symm (o-o)=0; rw [sub_self,map_zero]
    have hσ0 : σ x=0 := by change nullAreaGraphProjection (Z x)=_; rw [hZ0,map_zero]
    have hCo : ContinuousAt (fun y:P => e (b y)) x :=
      ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hpx)).comp (f:=b) hb.continuousAt
    have hZ : ContinuousAt Z x := D.L.symm.continuous.continuousAt.comp (hCo.sub continuousAt_const)
    have hσ : ContinuousAt σ x := nullAreaGraphProjection.continuous.continuousAt.comp hZ
    have hW (B : (t:P)→TVec (b t)) (hB : ContinuousAt (fun y => chartForward p (b y) (B y)) x) :
        ContinuousAt (w B) x := (nullAreaGraphProjection.continuous.comp D.L.symm.continuous).continuousAt.comp
          (f:=fun y => chartForward p (b y) (B y)) hB
    have hsnd : ContinuousAt (Prod.snd : (ℝ×ℝ)×P→P) (0,x) := continuous_snd.continuousAt
    have hc₁ : ContinuousAt (fun z:(ℝ×ℝ)×P => z.1.1) (0,x) := (continuous_fst.comp continuous_fst).continuousAt
    have hc₂ : ContinuousAt (fun z:(ℝ×ℝ)×P => z.1.2) (0,x) := (continuous_snd.comp continuous_fst).continuousAt
    let π : (ℝ×ℝ)×P→P := Prod.snd
    have hσπ : ContinuousAt (σ ∘ π) (0,x) := hσ.comp (f:=π) hsnd
    have hUπ : ContinuousAt (w U ∘ π) (0,x) := (hW U (hRead x).1).comp (f:=π) hsnd
    have hWπ : ContinuousAt (w W ∘ π) (0,x) := (hW W (hRead x).2).comp (f:=π) hsnd
    have hφ : ContinuousAt φ (0,x) := hσπ.prodMk ((hc₁.smul hUπ).add (hc₂.smul hWπ))
    have hφ0 : φ (0,x)=(0,0) := by simp only [φ,hσ0,Prod.fst_zero,Prod.snd_zero,zero_smul,add_zero]
    obtain ⟨R,hR,hTan⟩ := D.other_end_actual_original_orthogonal_screen_reconstructs_as_graph_tangents_at_every_moving_center_in_the_same_room hD
    obtain ⟨A,_,hA0,hAH,hLoc⟩ := D.other_end_actual_first_tangent_launch_in_one_visible_room_stays_on_the_original_ordinary_horizon hD (hH x).2
    obtain ⟨B,hBO,hB0,hStay⟩ := hLoc 0 hA0
    have hB : φ ⁻¹' B ∈𝓝 ((0:ℝ×ℝ),x) := hφ.preimage_mem_nhds (hBO.mem_nhds (hφ0.symm ▸ hB0))
    have hZb : Z x∈ball (0:SpaceTimeModel) D.R := by rw [hZ0]; exact mem_ball_self D.radius_pos
    have hσb : σ x∈ball (0:SpaceModel) R := by rw [hσ0]; exact mem_ball_self hR
    have hParam : ∀ᶠ y in 𝓝 x, b y∈e.source ∧ Z y∈ball (0:SpaceTimeModel) D.R ∧ σ y∈ball (0:SpaceModel) R := by
      filter_upwards [(hb.continuousAt (x:=x)).preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hpx),
        hZ.preimage_mem_nhds (isOpen_ball.mem_nhds hZb),
        hσ.preimage_mem_nhds (isOpen_ball.mem_nhds hσb)] with y hy hZ' hσ'
      exact ⟨hy,hZ',hσ'⟩
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hB,hsnd.tendsto.eventually hParam] with z hz hy
    let y := z.2
    have hy₀ : b y∈e.source := hy.1
    have hZY : X (σ y)=Z y := (D.other_end_actual_native_graph_recovery_at_every_ordinary_sheet_point_in_the_same_room
      (b y) hy₀ (hH y).1 hy.2.1).1
    have he : e (b y)=o+D.L (X (σ y)) := by
      rw [hZY]; change e (b y)=o+D.L (D.L.symm (e (b y)-o))
      rw [D.L.apply_symm_apply,add_comm o,sub_add_cancel]
    have hXroom : X (σ y)∈ball (0:SpaceTimeModel) D.R := by rw [hZY]; exact hy.2.1
    have hT := hTan (σ y) hy.2.2 (b y) hy₀ he hXroom (k y)
      (hSlots y).1 (hSlots y).2.1 (γ y) (hγ y).1 (hγ y).2.1 (hγ y).2.2.1 ((hγ y).2.2.2 p hy₀)
    have hPh := D.other_end_actual_written_first_launch_of_the_reconstructed_screen_is_exactly_the_prescribed_physical_phase
      (b y) hy₀ (σ y) (U y) (W y) he (hT (U y) (hSlots y).2.2.1) (hT (W y) (hSlots y).2.2.2) z.1
    obtain ⟨a,ha,he'⟩ := hStay (φ z) hz
    change H.actualExpBase (ClassificationInput.phaseOut p (horizonActualAffinePhase o D.L (X (σ y),
      fderiv ℝ X (σ y) (z.1.1 • w U y+z.1.2 • w W y))))=e.symm (o+D.L (X a)) at he'
    rw [hPh] at he'
    change H.actualExpBase (b y,z.1.1 • U y+z.1.2 • W y)∈H.HplusClosed ∧
      H.actualExpBase (b y,z.1.1 • U y+z.1.2 • W y)∈chronoFuture H.g H.timeDirection H.saturatedEnd
    let Eok := fun q:M => q∈H.HplusClosed ∧ q∈chronoFuture H.g H.timeDirection H.saturatedEnd
    exact (congrArg Eok he').mpr (hAH a ha)
  obtain ⟨ε,hε,h⟩ := horizon_generator_compact_frame_common_open_radius (interior Ω) isOpen_interior hAxis
  exact ⟨ε,hε,fun β hβ y => (show (β,y)∈Ω from interior_subset (h β hβ y))⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_first_screen_disk_has_one_uniform_radius_on_the_real_original_visible_sheet
