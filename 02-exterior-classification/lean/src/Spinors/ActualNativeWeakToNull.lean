import integration_tod3.SpinActualNativeAnnEquationToCube
import integration_tod3.SpinActualNativeCubeL2Transport
import integration_tod3.SpinActualNativePointwiseNull
import integration_tod3.SpinActualNativeMetricLocalExtension
import integration_tod3.SpinActualPhysicalDiracSmooth

/-! C30R L5022–33 in the original physical spatial metric. Starting
from the original weighted weak equation and genuine local L²
components, the same actual native spinor has a locally smooth
representative solving the actual native Dirac equation. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory TopologicalSpace SpinCompactness Tod4
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 1100000 in
theorem actual_native_weak_Dirac_has_smooth_null_representative
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (x : SpaceModel) (hx : x∈Ω)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (sym : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (u : SpaceModel→Spin) (uL : ActualNativeSpinLocalL2 Ω u)
    (ann : ∀ w,ActualNativeSpinTest Ω w→
      (∫ y,actualHorizontalChartDensity h y*hRe (u y) (actualNativeCovariantDirac h w y))=0) :
    ∃ (W : Set SpaceModel) (q : SpaceModel→Spin),IsOpen W ∧ x∈W ∧ W⊆Ω ∧
      (∀ a,ContDiffOn ℝ ∞ (fun y=>q y a) W) ∧
      q=ᵐ[(volume : Measure SpaceModel).restrict W] u ∧
      ∀ y∈W,actualNativeCovariantDirac h q y=0 := by
  obtain ⟨U,g,Uo,xU,UΩ,same,G,gs,gp⟩ := actual_native_spin_metric_physical_local_extension Ω O h x hx H sym pos
  let L := actualSpaceCubeCL
  let V := actualCubeImageOpen U Uo
  have LV : L x∈V := by
    change L.symm (L x)∈U
    rwa [L.symm_apply_apply]
  have Ueq : actualSpaceCubeEquiv ⁻¹' (V : Set CubePoint)=U := by
    ext y
    change L.symm (actualSpaceCubeEquiv y)∈U ↔ y∈U
    rw [actual_spaceCubeEquiv_sameCL,L.symm_apply_apply]
  have cL : writtenSpinLocalL2 V (fun y=>u (L.symm y)) :=
    actual_native_spin_LocalL2_writes_cube V u (Ueq.symm ▸ actual_native_spin_LocalL2_restrict UΩ uL)
  obtain ⟨rows,B,ρs,ρp,rowI⟩ := actual_physical_cube_spin_coefficients g G gs gp
  obtain ⟨W,xW,WV,w,cw,ww⟩ := actual_weighted_Dirac_annihilator_smooth_at
    V (L x) LV (fun y=>u (L.symm y)) (actualPhysicalCubeSpinRows g) (actualPhysicalCubeSpinLower g)
    rows B (rowI (L x)) (actualPhysicalCubeSpinDensity g) ρs ρp cL
    (actual_native_spin_ann_equation_transfers_cube Ω U Uo UΩ h g (fun y hy=>(same hy).symm) u ann)
  let P := actualSpaceCubeEquiv ⁻¹' (W : Set CubePoint)
  let q : SpaceModel→Spin := fun y=>w (L y)
  have Popen : IsOpen P := by
    have E : (actualSpaceCubeEquiv : SpaceModel→CubePoint)=L := funext actual_spaceCubeEquiv_sameCL
    unfold P
    rw [E]
    exact W.isOpen.preimage L.continuous
  have xP : x∈P := by
    change actualSpaceCubeEquiv x∈W
    rwa [actual_spaceCubeEquiv_sameCL]
  have PΩ : P⊆Ω := by
    have B' : P⊆actualSpaceCubeEquiv ⁻¹' (V : Set CubePoint) := preimage_mono WV
    rw [Ueq] at B'
    exact B'.trans UΩ
  have qC (a : Fin 2) : ContDiffOn ℝ ∞ (fun y=>q y a) P := by
    have m : MapsTo L P W := fun y hy=>by
      change actualSpaceCubeEquiv y∈W at hy
      rwa [actual_spaceCubeEquiv_sameCL] at hy
    exact (cw a).comp L.contDiff.contDiffOn m
  have qA : q=ᵐ[(volume : Measure SpaceModel).restrict P] u :=
    actual_cube_spin_representative_back_to_native W u w ww
  have aq : ∀ z,ActualNativeSpinTest P z→
      (∫ y,actualHorizontalChartDensity h y*hRe (q y) (actualNativeCovariantDirac h z y))=0 := by
    intro z hz
    have ZΩ : ActualNativeSpinTest Ω z :=
      fun a=>⟨(hz a).1,(hz a).2.1,(hz a).2.2.trans PΩ⟩
    have e := (ae_restrict_iff' Popen.measurableSet).mp qA
    have s : (fun y=>actualHorizontalChartDensity h y*hRe (q y) (actualNativeCovariantDirac h z y))=ᵐ[
        (volume : Measure SpaceModel)] fun y=>actualHorizontalChartDensity h y*hRe (u y)
          (actualNativeCovariantDirac h z y) := by
      filter_upwards [e] with y hy
      by_cases hyP : y∈P
      · rw [hy hyP]
      · have z₀ := actual_native_spin_Dirac_true_test_zero h z y (fun a p=>hyP ((hz a).2.2 p))
        simp [z₀,hRe]
    rw [integral_congr_ae s]
    exact ann z ZΩ
  exact ⟨P,q,Popen,xP,PΩ,qC,qA,fun y hy=>
    actual_native_smooth_weighted_annihilator_is_Dirac_null P Popen h
      (fun a b=>(H a b).mono PΩ) (fun y hy=>sym y (PΩ hy))
      (fun y hy=>pos y (PΩ hy)) q qC aq y hy⟩

#print axioms actual_native_weak_Dirac_has_smooth_null_representative
end
end EMClassification.Tod3.SpinClifford
