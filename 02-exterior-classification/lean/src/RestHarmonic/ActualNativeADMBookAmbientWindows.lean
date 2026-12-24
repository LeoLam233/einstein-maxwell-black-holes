import integration_tod3.RestActualNativeADMBookFullWindows
import integration_tod3.RestActualNativeInverseAmbientWindow
import integration_tod3.RestActualNoInnerSameMassGraphHorizon
import integration_tod3.RestActualNoInnerProductRadius

/-! Every actual original ambient chart sees the same normalized
Killing clock and the same maximal graph leaf in the true stationary
coordinates of the retained ADM book, before any zero-mass reduction. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def restMassActualNativeGraphNormalizedClock
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
    (D : RestActualOriginalPhysicalEndReceipt H τ) (u : OrbitSpace H.flow H.outside→ℝ) (x : M) : ℝ :=
  D.a*restMassNativeProductClock (restMassActualOriginalGraphGlobalProduct D.product u) x

theorem RestMassActualOneGraphNativeADMBook.true_ambient_window
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
    {D : RestActualOriginalPhysicalEndReceipt H τ} {u : OrbitSpace H.flow H.outside→ℝ}
    {e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel}
    (K : RestMassActualOneGraphNativeADMBook H τ D u e)
    (tag : K.hasNativeWindows) (a : M) (q : OrbitSpace H.flow H.outside) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiff CutModel RModel ∞ u →
    let S := restMassActualOriginalGraphGlobalProduct D.product u
    let A := extChartAt STModel a
    let B := A.target∩A.symm ⁻¹' H.outside
    ∃ G : RestMassActualStationaryGraphWindow (K.foliation q) (coordTensor H.g a)
         (restMassActualNativeGraphNormalizedClock D u ∘ A.symm),
      G.U⊆B ∧
      (∀ x (hx : x∈B),x∈G.U ↔ (S.symm ⟨A.symm x,hx.2⟩).2∈(K.atlas.chart q).source) ∧
      (∀ x (hx : x∈B),x∈G.U →
        G.f x=restMassActualProductChartWrite S (K.atlas.chart q) D.a⁻¹ ⟨A.symm x,hx.2⟩) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ (OrbitSpace H.flow H.outside) := H.actualOrbitIsManifold
  intro uC
  let S := restMassActualOriginalGraphGlobalProduct D.product u
  let A := extChartAt STModel a
  let E := K.atlas.chart q
  let c := D.a⁻¹
  let C := K.foliation q
  let X := restActualGraphProjection ⁻¹' E.target
  let s := fun z=>(restMassActualProductChartRead S E c z).val
  obtain ⟨Cs,Ci⟩ := rest_mass_actual_original_graph_global_product_smooth_both_ways
    D.product u uC D.productSmooth D.productInverseSmooth
  have SS := rest_mass_actual_graph_global_product_has_same_flow D.product u D.flow
  obtain ⟨_,_,_,_,_,_,st⟩ := rest_mass_actual_any_true_product_orbit_chart_reads_original_electrovac
    S E c (inv_ne_zero D.a0.ne') Cs Ci (K.smoothCharts.1 q) (K.smoothCharts.2 q) SS
  obtain ⟨V,k,Vo,VB,kC,into,rk,mem,eq,_,read⟩ :=
    rest_mass_actual_product_native_true_inverse_ambient_window S E c (inv_ne_zero D.a0.ne')
      Cs Ci (K.smoothCharts.1 q) (K.smoothCharts.2 q) a
  obtain ⟨t,met,_,norma,dom,lapse⟩ := tag q
  have intoC : MapsTo k V C.U := dom.symm ▸ into
  have clock : EqOn (restMassActualNativeGraphNormalizedClock D u ∘ A.symm) (fun x=>k x 0) V := by
    intro x hx
    have j := VB hx
    change restMassActualNativeGraphNormalizedClock D u (A.symm x)=k x 0
    rw [eq x j hx]
    change D.a*restMassNativeProductClock S (A.symm x)=
      restTimeWrittenSlice (c⁻¹*(S.symm ⟨A.symm x,j.2⟩).1) (E (S.symm ⟨A.symm x,j.2⟩).2) 0
    rw [(rest_time_written_slice_reads _ _ (0:Ix3)).1]
    have hO : A.symm x∈(H.actualOutsideOpen : Set M) := j.2
    unfold restMassNativeProductClock c
    rw [dite_eq_left hO,inv_inv]
  have stC (z : SpaceTimeModel) (hz : z∈C.U) :
      C.W.metric z=C.W.metric (restTimeWrittenSlice C.τ (restActualGraphProjection z)) := by
    have hzX : z∈X := by
      change z∈restActualGraphProjection ⁻¹' (K.atlas.chart q).target
      rw [←dom]
      exact hz
    let y := restActualGraphProjection z
    have zz : restTimeWrittenSlice (z 0) y=z := by
      unfold y
      rw [rest_mass_actual_harmonic_true_graph_projection_eq_spatial,
        rest_mass_actual_written_time_and_space_reconstitute_same_point]
    have zEq : z+(-(z 0)) • eAxis 0=restTimeWrittenSlice C.τ y := by
      calc
        z+(-(z 0)) • eAxis 0=restTimeWrittenSlice (z 0) y+(-(z 0)) • eAxis 0 :=
          congrArg (fun w : SpaceTimeModel=>w+(-(z 0)) • eAxis 0) zz.symm
        _=_ := by rw [rest_mass_actual_written_time_translate_axis_exact,add_neg_cancel,t]
    have hz' : restTimeWrittenSlice C.τ y∈X := by
      change restActualGraphProjection (restTimeWrittenSlice C.τ y)∈E.target
      rw [rest_actual_graph_projection_slice]
      exact hzX
    have S₁ := (st z hzX (-(z 0))).1
    rw [zEq] at S₁
    exact (met hzX).trans (S₁.symm.trans (met hz').symm)
  let G : RestMassActualStationaryGraphWindow C (coordTensor H.g a)
      (restMassActualNativeGraphNormalizedClock D u ∘ A.symm) := {
    U := V
    f := k
    Uo := Vo
    physical := fun x hx=>by
      have Q := read H.g hx
      change coordTensor H.g a x=actualCoordinatePull k (restMassActualNativeSpacetimeTensorPull s H.g) x at Q
      unfold actualCoordinatePull at Q ⊢
      rw [met (into hx)]
      exact Q
    maps := intoC
    smooth := fun x hx=>(((kC x hx).contDiffAt (Vo.mem_nhds hx)).of_le (by simp))
    rank := rk
    clock := clock
    written := dom.symm ▸ (fun _ h=>h)
    stationary := stC
    lapse := lapse
    normal := norma }
  exact ⟨G,VB,mem,eq⟩

#print axioms RestMassActualOneGraphNativeADMBook.true_ambient_window
end
end EMClassification.Tod3.RestHarmonic
