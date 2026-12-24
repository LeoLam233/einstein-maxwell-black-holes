import integration_tod3.SpinActualNativeEnergyGerms
import integration_tod3.SpinActualNativeCompactMetricExtension

/-! The original same-spinor current identity on a genuine local
written chart. A plateau is used only to evaluate the existing
global-coordinate computation; its derivatives do not occur in
the original local formula. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Tod4 SpinRegularization
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem actual_native_same_spin_energy_on_open_chart
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (x : SpaceModel) (hx : x∈Ω)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω)
    (sy : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (Z : ∀ a,ContDiffOn ℝ ∞ (fun y=>z y a) Ω)
    (τ : SpaceModel→ℝ) (τs : ContDiffOn ℝ ∞ τ Ω) (p : 0<τ x) :
    let f := actualNativeRegSpinF z τ
    let df := actualNativeFrameD h f x
    4*dot df df+actualNativeFullScalarCurvature h x/2*(f x)^2+
      actualNativeFrameSpinEnergyCost h z τ x=
      actualNativeFrameSpinEnergySource h z τ x+
      actualHorizontalIntrinsicDivergence h (actualNativeSpinEnergyCurrent h z τ) x := by
  intro f df
  obtain ⟨χ,CS,CK,CH,CB,CI⟩ := actual_native_compact_spatial_plateau
    (isCompact_singleton (x:=x)) O (singleton_subset_iff.mpr hx)
  let g := actualNativeSpatialExtendMetric χ h
  let u := fun y=>χ y • z y
  let t := fun y=>χ y*τ y
  have C : χ=ᶠ[𝓝 x](fun _=>(1:ℝ)) := by simpa only [nhdsSet_singleton] using CI
  have E₀ : g=ᶠ[𝓝 x] h := by
    exact C.mono (fun y q=>by
      change χ y=1 at q
      simp only [g,actualNativeSpatialExtendMetric,q,one_smul,sub_self,zero_smul,add_zero])
  have E₁ : u=ᶠ[𝓝 x] z := C.mono (fun y q=>by
    change χ y=1 at q
    simp only [u,q,one_smul])
  have E₂ : t=ᶠ[𝓝 x] τ := C.mono (fun y q=>by
    change χ y=1 at q
    simp only [t,q,one_mul])
  obtain ⟨GS,GU,GP⟩ := actual_native_cutoff_metric_extension O χ h CS CH CB H sy po
  have US (a : Fin 2) : ContDiff ℝ ∞ (fun y=>u y a) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases yΩ : y∈Ω
    · exact CS.contDiffAt.smul ((Z a).contDiffAt (O.mem_nhds yΩ))
    · have K : y∉tsupport χ := fun h=>yΩ (CH h)
      have N : ∀ᶠ y' in 𝓝 y,y'∉tsupport χ := (isClosed_tsupport _).isOpen_compl.mem_nhds K
      have W : (fun y'=>u y' a)=ᶠ[𝓝 y](fun _=>(0:ℂ)) :=
        N.mono (fun y' h=>by simp only [u,image_eq_zero_of_notMem_tsupport h,zero_smul,Pi.zero_apply])
      exact contDiffAt_const.congr_of_eventuallyEq W
  have TS : ContDiff ℝ ∞ t := actual_native_cutoff_local_smooth_product O χ τ CS CH τs
  have pt : 0<t x := by rwa [E₂.self_of_nhds]
  have J := actual_native_arbitrary_chart_spin_energy g GS GU GP u US t x
    (TS.differentiable (by simp) x) pt
  dsimp only at J
  obtain ⟨F,D,A,B,Q⟩ := actual_native_spin_energy_data_on_same_germ E₀ E₁ E₂
  rw [F,D,A,B,Q,actual_native_scalar_curvature_on_same_germ E₀] at J
  exact J

#print axioms actual_native_same_spin_energy_on_open_chart
end
end EMClassification.Tod3.SpinClifford