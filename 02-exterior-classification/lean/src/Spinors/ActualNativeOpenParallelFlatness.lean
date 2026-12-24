import integration_tod3.SpinActualNativeCorollaryFlat
import integration_tod3.SpinActualNativeEnergyGerms
import integration_tod3.SpinActualNativeCompactMetricExtension

/-! Recover full conformal Riemann flatness from the real local smooth
parallel limit on a physical interior chart. The growing proof
does not need a globally smooth chart coordinator or spinor. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13500000

theorem actual_native_riemann_matrix_same_metric_germ
    {h g : SpatialCov2} {x : SpaceModel} (H : h=ᶠ[𝓝 x] g) (i j : Ix3) :
    actualNativeOriginalRiemannMatrix h i j x=actualNativeOriginalRiemannMatrix g i j x := by
  have E (U V : SpaceModel) :
      (fun y=>normCutIntrinsicGamma h y U V)=ᶠ[𝓝 x](fun y=>normCutIntrinsicGamma g y U V) :=
    (eventually_eventually_nhds.2 H).mono (fun _ q=>actual_native_spatial_connection_on_same_germ q U V)
  have R (U V W : SpaceModel) :
      normCutIntrinsicR (normCutIntrinsicGamma h) x U V W=
      normCutIntrinsicR (normCutIntrinsicGamma g) x U V W := by
    unfold normCutIntrinsicR
    rw [(E V W).fderiv_eq,(E U W).fderiv_eq]
    simp only [actual_native_spatial_connection_on_same_germ H]
  ext a b
  exact congrArg (fun v : SpaceModel=>v a) (R (endUnitAxis i) (endUnitAxis j) (endUnitAxis b))

theorem actual_native_improved_connection_same_three_germs
    {h g : SpatialCov2} {u v : SpaceModel→ℝ} {q z : SpaceModel→Spin}
    {x : SpaceModel} (H : h=ᶠ[𝓝 x] g) (U : u=ᶠ[𝓝 x] v) (Q : q=ᶠ[𝓝 x] z) (i : Ix3) :
    actualNativeSpinImprovedCov h u i q x=actualNativeSpinImprovedCov g v i z x := by
  have d : actualNativeSpinPartial i q x=actualNativeSpinPartial i z x := by
    funext a
    have E : (fun y=>q y a)=ᶠ[𝓝 x](fun y=>z y a) := Q.mono (fun _ e=>congrFun e a)
    unfold actualNativeSpinPartial
    rw [E.fderiv_eq]
  have G : actualNativeSpinFrameGamma h x i=actualNativeSpinFrameGamma g x i := by
    unfold actualNativeSpinFrameGamma actualNativeSpinConnection
    rw [H.self_of_nhds,actual_native_spin_Gamma_metric_germ H i,
      actual_native_spin_PartialMatrix_germ (H.mono (fun y hy=>congrArg actualSpinCoframe hy)) i]
  have dU (j : Ix3) : normCutSpatialPartial u x j=normCutSpatialPartial v x j :=
    congrArg (fun m : SpaceModel→L[ℝ]ℝ=>m (endUnitAxis j)) U.fderiv_eq
  unfold actualNativeSpinImprovedCov actualNativeSpinCov
  rw [H.self_of_nhds,G,d,Q.self_of_nhds,show (fun j=>normCutSpatialPartial u x j)=
    (fun j=>normCutSpatialPartial v x j) from funext dU]

theorem actual_native_open_improved_parallel_gives_same_conformal_flat
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (sy : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω)
    (q : SpaceModel→Spin) (Q : ∀ a,ContDiffOn ℝ ∞ (fun y=>q y a) Ω)
    (parallel : ∀ y∈Ω,∀ i,actualNativeSpinImprovedCov h u i q y=0)
    (nz : q x≠0) (i j : Ix3) :
    actualNativeOriginalRiemannMatrix (nativeSpinConformalMetric h (fun y=>Real.exp (u y))) i j x=0 := by
  obtain ⟨χ,C,_compact,cs,cb,one⟩ := actual_native_compact_spatial_plateau (K:={x}) (Ω:=Ω)
    isCompact_singleton O (singleton_subset_iff.mpr hx)
  let g := actualNativeSpatialExtendMetric χ h
  let v := fun y=>χ y*u y
  let z := fun y=>(χ y:ℂ) • q y
  obtain ⟨gs,gg,gp⟩ := actual_native_cutoff_metric_extension O χ h C cs cb H sy po
  have sv : ContDiff ℝ ∞ v := actual_native_cutoff_local_smooth_product O χ u C cs U
  have sz (a : Fin 2) : ContDiff ℝ ∞ (fun y=>z y a) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y∈Ω
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y C.contDiffAt).mul
        ((Q a).contDiffAt (O.mem_nhds hy))
    · have off : y∉tsupport χ := fun name=>hy (cs name)
      have L : (fun w=>z w a)=ᶠ[𝓝 y](fun _=>(0:ℂ)) :=
        ((isClosed_tsupport χ).isOpen_compl.eventually_mem off).mono (fun w hw=>by
          have D := image_eq_zero_of_notMem_tsupport (f:=χ) (x:=w) hw
          simp [z,D])
      exact contDiffAt_const.congr_of_eventuallyEq L
  have one' : χ=ᶠ[𝓝 x](fun _=>1) := by simpa only [nhdsSet_singleton] using one
  have openNear : ∃ V : Set SpaceModel,IsOpen V ∧ x∈V ∧ V⊆Ω ∧ EqOn χ (fun _=>1) V := by
    obtain ⟨W,sub,wo,wx⟩ := mem_nhds_iff.mp (show {y : SpaceModel|χ y=1}∈𝓝 x from one')
    exact ⟨W∩Ω,wo.inter O,⟨wx,hx⟩,inter_subset_right,fun y hy=>sub hy.1⟩
  obtain ⟨V,Vopen,xV,VΩ,Vχ⟩ := openNear
  have germs (y : SpaceModel) (hy : y∈V) :
      g=ᶠ[𝓝 y]h ∧ v=ᶠ[𝓝 y]u ∧ z=ᶠ[𝓝 y]q := by
    have J : χ=ᶠ[𝓝 y](fun _=>1) := (Vopen.eventually_mem hy).mono (fun _ hw=>Vχ hw)
    exact ⟨J.mono fun _ e=>by simp [g,actualNativeSpatialExtendMetric,e],
      J.mono fun _ e=>by simp [v,e],J.mono fun _ e=>by simp [z,e]⟩
  have P (y : SpaceModel) (hy : y∈V) (a : Ix3) :
      actualNativeSpinImprovedCov g v a z y=0 := by
    obtain ⟨H',U',Z'⟩ := germs y hy
    exact (actual_native_improved_connection_same_three_germs H' U' Z' a).trans (parallel y (VΩ hy) a)
  have ng : z x≠0 := by simpa only [(germs x xV).2.2.eq_of_nhds] using nz
  have B := actual_native_improved_parallel_gives_conformal_flat g v gs sv gg gp V Vopen x xV z sz P ng i j
  have K : nativeSpinConformalMetric g (fun w=>Real.exp (v w))=ᶠ[𝓝 x]
      nativeSpinConformalMetric h (fun w=>Real.exp (u w)) := by
    filter_upwards [(germs x xV).1,(germs x xV).2.1] with w hq hU
    change g w=h w at hq
    change v w=u w at hU
    simp only [nativeSpinConformalMetric,hq,hU]
  exact (actual_native_riemann_matrix_same_metric_germ K i j).symm.trans B

#print axioms actual_native_riemann_matrix_same_metric_germ
#print axioms actual_native_improved_connection_same_three_germs
#print axioms actual_native_open_improved_parallel_gives_same_conformal_flat
end
end EMClassification.Tod3.SpinClifford