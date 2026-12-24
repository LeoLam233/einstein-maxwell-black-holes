import integration_tod3.SpinActualNativeGrowingTest
import integration_tod3.SpinActualNativeAsymptoticConnection
import integration_tod3.SpinActualNativeDiracMetricGerm
import integration_tod3.SpinActualNativeCompactMetricExtension

/-! The conformal Dirac identity used for the growing seed is a
local identity on the registered physical chart. The auxiliary
compact plateau only proves a germ fact; no global extension of
the physical h or positive scale is imposed in its statement. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

theorem actual_native_open_growing_conformal_source
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (Λ : SpaceModel→ℝ)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω)
    (Λs : ContDiffOn ℝ ∞ Λ Ω)
    (sy : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (lp : ∀ y∈Ω,0<Λ y) (x : SpaceModel) (hx : x∈Ω) :
    actualNativeCovariantDirac h (actualNativeGrowingSpin Λ) x=
      ((Λ x)^2:ℝ) • actualNativeCovariantDirac (nativeSpinConformalMetric h Λ)
        (fun _=>actualNativeDistinguishedUnitSpin) x := by
  obtain ⟨χ,C,_compact,cs,cb,one⟩ := actual_native_compact_spatial_plateau (K:={x}) (Ω:=Ω)
    isCompact_singleton O (singleton_subset_iff.mpr hx)
  let g := actualNativeSpatialExtendMetric χ h
  let L := fun y=>χ y*Λ y+(1-χ y)
  obtain ⟨G,sg,pg⟩ := actual_native_cutoff_metric_extension O χ h C cs cb H sy po
  have LG : ContDiff ℝ ∞ L :=
    (actual_native_cutoff_local_smooth_product O χ Λ C cs Λs).add (contDiff_const.sub C)
  have Lp (y : SpaceModel) : 0<L y := by
    by_cases hy : y∈Ω
    · rcases lt_or_eq_of_le (cb y).1 with H'|E
      · exact add_pos_of_pos_of_nonneg (mul_pos H' (lp y hy)) (sub_nonneg.mpr (cb y).2)
      · unfold L
        rw [←E,zero_mul,sub_zero,zero_add]
        norm_num
    · have E : χ y=0 := image_eq_zero_of_notMem_tsupport (fun h=>hy (cs h))
      simp [L,E]
  have one' : χ=ᶠ[𝓝 x](fun _=>1) := by simpa only [nhdsSet_singleton] using one
  have gEq : g=ᶠ[𝓝 x]h := by
    have D := actual_native_cutoff_metric_extension_germ χ h one
    simpa only [nhdsSet_singleton] using D
  have LEq : L=ᶠ[𝓝 x]Λ := one'.mono fun w hw=>by simp [L,show χ w=1 from hw]
  have growEq : actualNativeGrowingSpin L=ᶠ[𝓝 x]actualNativeGrowingSpin Λ :=
    LEq.mono fun y q=>by
      change L y=Λ y at q
      simp only [actualNativeGrowingSpin,q]
  have hHatEq : nativeSpinConformalMetric g L=ᶠ[𝓝 x]nativeSpinConformalMetric h Λ := by
    filter_upwards [gEq,LEq] with y hg hL
    change g y=h y at hg
    change L y=Λ y at hL
    simp only [nativeSpinConformalMetric,hg,hL]
  have E := actual_native_growing_spin_conformal_source g L G sg pg Lp x
    (LG.differentiable (by simp) x)
  rw [actual_native_Dirac_spinor_germ g x _ _ growEq,actual_native_spin_Dirac_metric_germ gEq,
    actual_native_spin_Dirac_metric_germ hHatEq,LEq.eq_of_nhds] at E
  exact E

theorem actual_native_metric_axis_jet_same_open_germ
    {h g : SpatialCov2} {x : SpaceModel} (same : h=ᶠ[𝓝 x]g) :
    actualNativeMetricAxisJetCost h x=actualNativeMetricAxisJetCost g x := by
  have E : (fun y i j=>h y i j)=ᶠ[𝓝 x](fun y i j=>g y i j) :=
    same.mono fun _ h=>funext (fun i=>funext (fun j=>congrFun (congrFun h i) j))
  unfold actualNativeMetricAxisJetCost
  rw [E.fderiv_eq]

#print axioms actual_native_open_growing_conformal_source
#print axioms actual_native_metric_axis_jet_same_open_germ
end
end EMClassification.Tod3.SpinClifford