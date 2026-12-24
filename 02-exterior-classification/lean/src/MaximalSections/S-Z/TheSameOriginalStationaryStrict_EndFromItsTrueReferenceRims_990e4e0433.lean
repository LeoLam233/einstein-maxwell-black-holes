import C30RTod5TheSamePhysicalStationarySymbolSuppliesItsOwnPositiveCoframeToTheOriginalBarrierComparisonR3

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

local notation "Slope" => SpaceModel→L[ℝ]ℝ
local notation "HeightHessian" => SpaceModel→L[ℝ]Slope

def c30rTod5StationaryGraphDivergenceInItsOwnRead
    (G : Cov2) (read : SpaceModel→SpaceTimeModel) (u : SpaceModel→ℝ) (y : SpaceModel) : ℝ :=
  ∑ i : Ix3,
    fderiv ℝ (fun q=>c30rTod5StationaryFluxOfReadSlope G read (q,fderiv ℝ u q)) y (endUnitAxis i) i

variable {X : Type*} [TopologicalSpace X]

/-- Read the same two heights in an actual open stationary chart of the
filled end. All graph derivatives and both sources use the same literal
local four-metric and the same physical pressure. -/
structure C30RTod5ActualStrictStationaryBarrierRoom (u b : X→ℝ) (z : X) where
  chart : OpenPartialHomeomorph X SpaceModel
  origin : z∈chart.source
  G : Cov2
  read : SpaceModel→SpaceTimeModel
  uD : ∀ᶠ y in 𝓝 (chart z),DifferentiableAt ℝ (u∘chart.symm) y
  bD : ∀ᶠ y in 𝓝 (chart z),DifferentiableAt ℝ (b∘chart.symm) y
  Hu : HeightHessian
  Hb : HeightHessian
  u₂ : HasFDerivAt (fderiv ℝ (u∘chart.symm)) Hu (chart z)
  b₂ : HasFDerivAt (fderiv ℝ (b∘chart.symm)) Hb (chart z)
  K : SpaceModel×Slope→L[ℝ]SpaceModel
  fluxD : HasFDerivAt (c30rTod5StationaryFluxOfReadSlope G read) K
    (chart z,fderiv ℝ (u∘chart.symm) (chart z))
  neg : (G (read (chart z))).det<0
  sym : ((G (read (chart z)))⁻¹).transpose=(G (read (chart z)))⁻¹
  pressure : 0<stationaryGraphPressure G
    (fun _ j=>fderiv ℝ (u∘chart.symm) (chart z) (endUnitAxis j)) (read (chart z))
  symbol : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic
    (c30rTod5ActualPositiveStationarySymbol G (read (chart z)) (fderiv ℝ (u∘chart.symm) (chart z))) v
  strict :
    c30rTod5StationaryGraphDivergenceInItsOwnRead G read (b∘chart.symm) (chart z)<
    c30rTod5StationaryGraphDivergenceInItsOwnRead G read (u∘chart.symm) (chart z)

theorem C30RTod5ActualStrictStationaryBarrierRoom.noTrueInteriorUpperContact
    {u b : X→ℝ} {z : X} (R : C30RTod5ActualStrictStationaryBarrierRoom u b z)
    (bad : IsLocalMax (fun x=>u x-b x) z) : False := by
  let e := R.chart
  let q := e z
  let p := fderiv ℝ (u∘e.symm) q
  let S := c30rTod5ActualPositiveStationarySymbol R.G (R.read q) p
  let w : Ix3→SpaceModel := fun j=>WithLp.toLp 2 (fun i=>actualSpinCoframe S j i)
  have F : ∀ ξ : Slope,R.K ((0:SpaceModel),ξ)=∑ j,ξ (w j) • w j :=
    c30rTod5_the_same_native_positive_principal_matrix_factors_the_exact_original_stationary_slope_linear_map
      R.G R.read q p R.neg R.sym R.pressure R.K R.fluxD R.symbol
  have hit : e.symm q=z := e.left_inv R.origin
  have qc : ContinuousAt e.symm q := e.symm.continuousAt (e.map_source R.origin)
  have locus : IsLocalMax (fun x=>(u∘e.symm) x-(b∘e.symm) x) q := by
    change ∀ᶠ x in 𝓝 q,u (e.symm x)-b (e.symm x)≤u (e.symm q)-b (e.symm q)
    rw [hit]
    have qc' : Tendsto e.symm (𝓝 q) (𝓝 z) := by
      change Tendsto e.symm (𝓝 q) (𝓝 (e.symm q)) at qc
      rwa [hit] at qc
    exact qc'.eventually (show ∀ᶠ x in 𝓝 z,u x-b x≤u z-b z from bad)
  let slot : Ix3→SpaceModel→ₗ[ℝ]ℝ :=
    fun i=>(PiLp.proj 2 (fun _ : Ix3=>ℝ) i).toLinearMap
  have readAxis (x : SpaceModel) : (∑ i,slot i x • endUnitAxis i)=x :=
    sum_smul_endUnitAxis x
  have H :=
    c30rTod5_the_actual_stationary_flux_divergence_orders_one_strict_upper_barrier_at_every_true_contact
      endUnitAxis slot readAxis (u∘e.symm) (b∘e.symm) q locus R.uD R.bD R.Hu R.Hb
      R.u₂ R.b₂ (c30rTod5StationaryFluxOfReadSlope R.G R.read) R.K R.fluxD w F
  exact (not_lt_of_ge H) R.strict

/-- A strict upper barrier controls the entire genuine compact end slab
from its actual reference rims. The compact support may include the
smooth doubled join as an interior point. Thus there is no extra
Dirichlet or angle assumption at the artificial seam. The lower
barrier is the same theorem with the two functions exchanged. -/
theorem c30rTod5_the_true_strict_stationary_graph_barrier_controls_the_whole_compact_end_from_only_its_actual_reference_rims
    (K : Set X) (KC : IsCompact K) (u b : X→ℝ)
    (UC : ContinuousOn u K) (BC : ContinuousOn b K)
    (rim : ∀ x∈K,x∈frontier K→u x≤b x)
    (rooms : ∀ x∈interior K,Nonempty (C30RTod5ActualStrictStationaryBarrierRoom u b x)) :
    ∀ x∈K,u x≤b x := by
  intro x X
  by_contra! bad
  let f := fun x=>u x-b x
  obtain ⟨z,Z,M⟩ := KC.exists_isMaxOn ⟨x,X⟩ (show ContinuousOn f K from UC.sub BC)
  have pos : 0<f z := (sub_pos.mpr bad).trans_le (M X)
  have inside : z∈interior K := by
    by_contra N
    exact (not_le_of_gt (sub_pos.mp pos)) (rim z Z ⟨subset_closure Z,N⟩)
  have badz : IsLocalMax f z := by
    change ∀ᶠ y in 𝓝 z,f y≤f z
    exact (isOpen_interior.eventually_mem inside).mono (fun y Y=>M (interior_subset Y))
  obtain ⟨R⟩ := rooms z inside
  exact R.noTrueInteriorUpperContact badz

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_true_strict_stationary_graph_barrier_controls_the_whole_compact_end_from_only_its_actual_reference_rims
