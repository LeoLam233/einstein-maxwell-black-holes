import C30RSeatSpin.OriginalPhysicalTheLiteralDepthPreservingAlphaRecutReadsEveryFinalSectionEventFromItsSameOriginalMaterialClockR3
import C30RSeatSpin.OriginalPhysicalTheSmallActualFinalHeightKeepsTheSameMovingAngleInsideItsOriginalLaunchChartAsAWholeGraphGermR2

/-! The height and moving angular point in the same actual alpha graph
are read from the original affine time of the final section. They are
not independent registrations: true local smoothness of the height
and the full physical germ follow on the prescribed old working chart. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic C30RSeatEnds StationaryRicci ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => (ℝ×ℝ)
local notation "W" => SpaceModel
local notation "PC" => 𝓘(ℝ,E)
local notation "KM" => RModel.prod PC

variable {M S C : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace W S] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold PC ∞ C]

local notation "Q" => OrbitSpace H.flow H.outside

set_option maxHeartbeats 1600000 in
theorem the_actual_smooth_final_section_and_its_literal_alpha_recut_have_their_own_native_scaled_height_derivative_and_physical_event_germ_on_each_late_compact_window
    (N : RestActualOriginalPhysicalEndReceipt H τ) (time : M→ℝ)
    (clock : ∀p:H.actualOutsideOpen,N.product.symm p=(time p.val,H.actualOrbitProjection p))
    (clockS : ContMDiffOn STModel RModel ∞ time H.outside)
    (k l : OpenPartialHomeomorph Q (ℝ×C)) (b δ : ℝ)
    (bd : Real.exp (-b)≤δ) (kt : k.target=Ioi b×ˢ(univ:Set C)) (lk : l.source=k.source)
    (up : Bool) (P : ℝ→C→C) (J : ℝ→ℝ×C→M) (Γ : C→ℝ) (Φ : C×ℝ→C)
    (Φc : Continuous Φ) (Φ0 : ∀y,Φ (y,0)=y)
    (Φadd : ∀y t s,Φ (y,t+s)=Φ (Φ (y,t),s))
    (invariant : ∀t y,Γ (Φ (y,t))=Γ y)
    (zero : ∀d>b,∀θ : C,
      let p := J (Γ θ*Real.exp (-d)) (-Real.exp d,Φ (θ,d))
      ∃hp:p∈H.outside,k.symm (d,θ)=H.actualOrbitProjection ⟨p,hp⟩ ∧ time p=0)
    (σ : Q→H.actualOutsideOpen) (σq : ∀q,H.actualOrbitProjection (σ q)=q)
    (i : C) (K : Set W) (Kc : IsCompact K) (e : ℝ→OpenPartialHomeomorph Q W) :
    letI : ChartedSpace W Q := H.actualOrbitChartedSpace
    let G := fun (r t : ℝ) (y : C)=>let a:=Φ (y,-Real.log r); J (Γ a*r) (t-1/r,a)
    let u := fun q=>orientedStationaryTime up (time (σ q).val)
    let a := fun q=>P (u q) (k q).2
    let s := fun n x=>(σ ((e n).symm x)).val
    let v := fun n x=>Real.exp (-n)*u ((e n).symm x)
    let η := fun n x=>a ((e n).symm x)
    ContMDiff CutModel STModel ∞ σ →
    ContMDiffOn CutModel KM ∞ k k.source → ContMDiffOn KM CutModel ∞ k.symm k.target →
    (∀r∈Ioo (0:ℝ) δ,∀t v θ,G r (t+orientedStationaryTime up v) (P (orientedStationaryTime up v) θ)=
      H.flow.eval v (G r t θ)) →
    (∀q∈k.source,l q=((k q).1,Φ (a q,Real.exp (-(k q).1)*u q))) →
    (∀ᶠ n : ℝ in atTop,(e n).source⊆l.source ∧ K⊆(e n).target ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ (e n).symm (e n).target ∧
      (∀x∈(e n).target,l ((e n).symm x)=(n-Real.log (x 0),(chartAt E i).symm (originalCylinderAxisCL x).2) ∧
        (l ((e n).symm x)).1= -Real.log (Real.exp (-n)*x 0))) →
    (∀x∈K,0<x 0) →
    (∀x∈K,actualEndFixedAlphaDirection x∈(chartAt E i).target) →
    TendstoUniformlyOn v (fun _=>0) atTop K →
    (∀ᶠ n : ℝ in atTop,∀x∈K,DifferentiableAt ℝ (v n) x) ∧
    (∀ᶠ n : ℝ in atTop,∀x∈K,∀ᶠ y in 𝓝 x,(∃q,s n y=(σ q).val) ∧
      s n y=originalChargedScaledCorotatingEvent J i Γ Φ (Real.exp (-n))
        (originalChargedNativePhaseVector (v n y,actualEndFixedAlphaRadius y,(chartAt E i) (η n y))) ∧
      Φ (η n y,actualEndFixedAlphaRadius y*v n y)=(chartAt E i).symm (actualEndFixedAlphaDirection y)) := by
  letI : ChartedSpace W Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro G u a s v η ss kf ki eqv rec late radius base vc
  have dv : ∀ᶠ n : ℝ in atTop,∀x∈K,DifferentiableAt ℝ (v n) x := by
    filter_upwards [late] with n h
    intro x hx
    let σM : Q→M := fun q=>(σ q).val
    have σsmooth : ContMDiff CutModel STModel ∞ σM :=
      (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp ss
    have localS : ContMDiffOn NativeSpaceModel STModel ∞ (s n) (e n).target := by
      change ContMDiffOn NativeSpaceModel STModel ∞ (σM ∘ (e n).symm) (e n).target
      exact σsmooth.comp_contMDiffOn h.2.2.1
    have alive : MapsTo (s n) (e n).target H.outside := fun y _=>(σ ((e n).symm y)).property
    have times : ContMDiffOn NativeSpaceModel RModel ∞ (time ∘ s n) (e n).target :=
      ContMDiffOn.comp clockS localS alive
    have t : ContDiffAt ℝ ∞ (fun y=>time (s n y)) x :=
      contMDiffAt_iff_contDiffAt.mp (times.contMDiffAt ((e n).open_target.mem_nhds (h.2.1 hx)))
    have signed : ContDiffAt ℝ ∞ (fun y=>u ((e n).symm y)) x := by
      change ContDiffAt ℝ ∞ (fun y=>orientedStationaryTime up (time (s n y))) x
      cases up <;> first | exact t | exact t.neg
    exact ((contDiffAt_const (c:=Real.exp (-n))).mul signed).differentiableAt (by simp)
  have vs : ∀ᶠ n : ℝ in atTop,∀x∈K,ContinuousAt (v n) x :=
    dv.mono (fun _ g x hx=>(g x hx).continuousAt)
  have phase :=
    the_same_true_small_fixed_alpha_height_keeps_its_real_moving_angle_in_its_own_original_chart_as_a_graph_germ
      atTop K Kc i Φ Φc Φ0 v vc vs base
  refine ⟨dv,?_⟩
  filter_upwards [late,phase] with n charts mv
  intro x hx
  obtain ⟨src,cut,_,read⟩ := charts
  have rx : 0<actualEndFixedAlphaRadius x := radius x hx
  have openR : ∀ᶠ y in 𝓝 x,0<y 0 :=
    (actualEndFixedAlphaRadius.continuous.continuousAt.eventually (Ioi_mem_nhds rx))
  filter_upwards [(e n).open_target.eventually_mem (cut hx),mv x hx,openR] with y hy hm rp
  have literal :=
    the_literal_alpha_recut_pays_the_exact_final_event_at_each_actual_positive_radius_without_a_sign_premise_on_the_entire_chart
      N time clock k l b δ bd kt lk up P J Γ Φ invariant zero σ σq kf ki eqv rec i n (e n) src read y hy rp
  have Hη : Φ ((chartAt E i).symm (actualEndFixedAlphaDirection y),-(actualEndFixedAlphaRadius y*v n y))=η n y := by
    rw [←literal.1,←Φadd,add_neg_cancel,Φ0]
  rw [Hη] at hm
  exact ⟨⟨(e n).symm y,rfl⟩,literal.2 i hm,literal.1⟩

#print axioms the_actual_smooth_final_section_and_its_literal_alpha_recut_have_their_own_native_scaled_height_derivative_and_physical_event_germ_on_each_late_compact_window

end
end EMClassification.Tod3.C30RSeatFlux
