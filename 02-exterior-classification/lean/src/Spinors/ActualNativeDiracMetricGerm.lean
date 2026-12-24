import integration_tod3.SpinActualNativeGreenDivergence
import integration_tod3.SpinActualNativeGreenIntegral

/-! Local coefficient modification away from the genuine chart
cannot modify the physical Dirac action on a test supported inside
that chart. This is the exact germ relation used by the local
annihilator regularity proof. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_native_spin_Gamma_metric_germ
    {h g : SpatialCov2} {x : SpaceModel} (e : h=ᶠ[𝓝 x] g) (i : Ix3) :
    actualNativeSpinGamma h i x=actualNativeSpinGamma g i x := by
  have E := e.self_of_nhds
  have d (a b k : Ix3) :
      normCutSpatialPartial (fun y=>h y a b) x k=
        normCutSpatialPartial (fun y=>g y a b) x k := by
    have H : (fun y=>h y a b)=ᶠ[𝓝 x] fun y=>g y a b :=
      e.mono (fun y hy=>congrFun (congrFun hy a) b)
    exact congrArg (fun M : SpaceModel→L[ℝ]ℝ=>M (endUnitAxis k)) H.fderiv_eq
  ext a b
  simp_rw [actualNativeSpinGamma,norm_original_true_spatial_Christoffel_axes,E,d]

theorem actual_native_spin_Dirac_metric_germ
    {h g : SpatialCov2} {x : SpaceModel} (e : h=ᶠ[𝓝 x] g) (z : SpaceModel→Spin) :
    actualNativeCovariantDirac h z x=actualNativeCovariantDirac g z x := by
  have E := e.self_of_nhds
  have V : actualNativeSpinFrameRow h x=actualNativeSpinFrameRow g x := by
    funext i a
    rw [actualNativeSpinFrameRow,actualNativeSpinFrameRow,E]
  have A : actualNativeSpinFrameGamma h x=actualNativeSpinFrameGamma g x := by
    funext i
    unfold actualNativeSpinFrameGamma actualNativeSpinConnection
    rw [E,actual_native_spin_Gamma_metric_germ e i,actual_native_spin_PartialMatrix_germ
      (e.mono (fun y hy=>congrArg actualSpinCoframe hy)) i]
  rw [actualNativeCovariantDirac,actualNativeCovariantDirac,V,A]

theorem actual_native_spin_Dirac_true_test_zero
    (h : SpatialCov2) (z : SpaceModel→Spin) (x : SpaceModel)
    (r : ∀ a,x∉tsupport (fun y=>z y a)) : actualNativeCovariantDirac h z x=0 := by
  have e : z x=0 := funext (fun a=>image_eq_zero_of_notMem_tsupport
    (f:=fun y=>z y a) (x:=x) (r a))
  have d (i : Ix3) : actualNativeSpinPartial i z x=0 := by
    funext a
    unfold actualNativeSpinPartial
    rw [fderiv_of_notMem_tsupport ℝ (r a)]
    rfl
  funext a
  simp [actualNativeCovariantDirac,actualCovariantDiracJet,writtenSpinConnection,clV,cl,d,e]
  fin_cases a <;> rfl

theorem actual_native_weighted_pair_metric_germ
    {h g : SpatialCov2} (Ω : Set SpaceModel) (O : IsOpen Ω) (near : EqOn h g Ω)
    (u z : SpaceModel→Spin) (s : ∀ a,tsupport (fun y=>z y a)⊆Ω) (x : SpaceModel) :
    actualHorizontalChartDensity h x*hRe (u x) (actualNativeCovariantDirac h z x)=
      actualHorizontalChartDensity g x*hRe (u x) (actualNativeCovariantDirac g z x) := by
  by_cases hx : x∈Ω
  · have nb : ∀ᶠ y in 𝓝 x,y∈Ω := O.mem_nhds hx
    have gef : h=ᶠ[𝓝 x] g := nb.mono (fun y hy=>near hy)
    rw [actual_native_spin_Dirac_metric_germ gef z,actualHorizontalChartDensity,
      actualHorizontalChartDensity,near hx]
  · have E (a : Fin 2) : x∉tsupport (fun y=>z y a) := fun p=>hx (s a p)
    rw [actual_native_spin_Dirac_true_test_zero h z x E,actual_native_spin_Dirac_true_test_zero g z x E]
    simp [hRe]

#print axioms actual_native_spin_Dirac_metric_germ
#print axioms actual_native_weighted_pair_metric_germ
end
end EMClassification.Tod3.SpinClifford
