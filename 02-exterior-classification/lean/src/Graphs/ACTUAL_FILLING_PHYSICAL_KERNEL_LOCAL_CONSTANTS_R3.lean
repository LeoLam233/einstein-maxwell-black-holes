import TOD4_GRAPH_WEAK_COMPLETION_R2
import TOD4_GRAPH_AE_CONSTANT_PATCHING_R2
import TOD4_GRAPH_ACTUAL_PHYSICAL_ATLAS_NULL_TRANSFER_R3

/-! The completed native graph has no zero-gradient kernel.
The local input is actual almost-everywhere constancy on
a neighborhood of each original point, not a separate
globally constant or mean-zero alternative. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ENNReal
noncomputable section

variable {B F : Type*} [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [PreconnectedSpace B]
  [CompactSpace B] [LocallyCompactSpace B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem actualFilling_physical_completed_gradient_kernel_from_local_constants
    (A : ActualSpatialMetricAtlas B)
    (D : Submodule ℝ (StationaryGraphHilbertPair (Lp ℝ 2 A.volume) (Lp F 2 A.volume)))
    (hCore : ∀ w∈D,(∫ y,stationaryGraphScalarRead w y ∂A.volume)=0)
    (u : StationaryGraphCompleted D) (g0 : stationaryGraphCompleteGradient D u=0)
    (loc : ∀ x : B,∃ U : Opens B,x∈U ∧ ∃ c : ℝ,
      (stationaryGraphCompleteScalar D u : B→ℝ)=ᵐ[A.volume.restrict U] (fun _=>c)) :
    u=0 := by
  let μ := A.volume
  let _ : IsLocallyFiniteMeasure μ := A.volume_locallyFinite
  let _ : IsFiniteMeasure μ := inferInstance
  let f := stationaryGraphCompleteScalar D u
  let c1 : MemLp (fun _ : B=>(1:ℝ)) 2 μ := memLp_const 1
  let one := c1.toLp _
  let T := (innerSL ℝ one).comp
    (stationaryGraphScalarRead : StationaryGraphHilbertPair (Lp ℝ 2 μ) (Lp F 2 μ)→L[ℝ] Lp ℝ 2 μ)
  have hOne : (one : B→ℝ)=ᵐ[μ] (fun _=>1) := c1.coeFn_toLp
  have H (w : StationaryGraphHilbertPair (Lp ℝ 2 μ) (Lp F 2 μ)) (hw : w∈D) : T w=0 := by
    change inner ℝ one (stationaryGraphScalarRead w)=0
    rw [MeasureTheory.L2.inner_def,←hCore w hw]
    apply integral_congr_ae
    filter_upwards [hOne] with y hy
    simp [hy]
  have hh := stationaryGraph_weakTest_closed D T H u
  change inner ℝ one f=0 at hh
  rw [MeasureTheory.L2.inner_def] at hh
  have hMean : (∫ y,f y ∂A.volume)=0 := by
    rw [←hh]
    apply integral_congr_ae
    filter_upwards [hOne] with y hy
    simp [hy]
  choose O Ox c oc using loc
  have cv : univ⊆⋃ x : B,(O x : Set B) := fun y _=>mem_iUnion.mpr ⟨y,Ox y⟩
  obtain ⟨p,hp⟩ := isLindelof_univ.indexed_countable_subcover
    (fun x=>(O x : Set B)) (fun x=>(O x).isOpen) cv
  let U := fun n : ℕ=>(O (p n) : Set B)
  have cov (x : B) : ∃ i,x∈U i := mem_iUnion.mp (hp (mem_univ x))
  have Z := stationaryGraph_ae_zero_of_locally_constant_mean_zero μ U f (fun n=>c (p n))
    (fun n=>(O (p n)).isOpen) cov
    (fun S o n=>(actualGraph_physical_atlas_open_positive A S o n).ne')
    (measure_ne_top μ univ) (fun n=>oc (p n)) hMean
  have H0 : f=0 := Lp.ext (Z.trans (Lp.coeFn_zero ℝ 2 μ).symm)
  have hn := stationaryGraph_complete_norm D u
  change ‖u‖^2=‖f‖^2+‖stationaryGraphCompleteGradient D u‖^2 at hn
  rw [H0,g0,norm_zero,norm_zero] at hn
  exact norm_eq_zero.mp (by nlinarith only [hn,norm_nonneg u])

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_physical_completed_gradient_kernel_from_local_constants
