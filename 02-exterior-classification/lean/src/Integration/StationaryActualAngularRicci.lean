import integration_tod3.StationaryActualConnectionAssembly

/-! C30R Eq. (rotation-ricci) in an actual stationary written
chart. Its source is the same concrete B=dζ from Maxwell.
The Christoffel and all chart derivatives come from the same
real family of metrics; no prescribed curvature jet is used. -/
namespace EMClassification.Tod3.StationaryRicci
open Filter Tod4
open scoped Topology BigOperators ContDiff
noncomputable section

def actualAngularRicciResidual (g : Cov2) (ζ : SpaceTimeModel→Cov)
    (x : SpaceTimeModel) (b c : I) : ℝ :=
  let G : Cov₂ := fun i j=>((g x)⁻¹ : Matrix I I ℝ) i j
  let k : Cov₂ := fun i j=>2*writtenStationaryGradY g x i j
  let B := writtenMatrix (writtenZetaExterior ζ) x;
  -(innerMixed G k B b c+innerMixed G k B c b)/2+fullInner G k B/4*g x b c

theorem actual_stationary_angular_Ricci
    (g : ℝ→Cov2) (θ : ℝ) (σ : SpaceTimeModel→ℝ) (ζ : SpaceTimeModel→Cov)
    (U : Set SpaceTimeModel) (hU : IsOpen U) (x : SpaceTimeModel) (hx : x∈U) (b c : I)
    (hGeom : ∀ y∈U,MetricConnectionAt (g θ) y)
    (hInv : ∀ y∈U,IsUnit (g θ y).det)
    (hσ : ∀ y∈U,ContDiffAt ℝ 2 σ y)
    (statG : ∀ i j,translationInvariantOn (eAxis 0) (fun u=>g θ u i j) U)
    (statZ : ∀ i,translationInvariantOn (eAxis 0) (fun u=>ζ u i) U)
    (hgU : ∀ i j,DifferentiableOn ℝ (fun u=>g θ u i j) U)
    (hζU : ∀ i,DifferentiableOn ℝ (fun u=>ζ u i) U)
    (hΓU : ∀ i j k,DifferentiableOn ℝ (fun u=>christoffel (g θ) u i j k) U)
    (hS : ∀ i j,DifferentiableOn ℝ (fun u=>writtenZetaSymmetricGrad (g θ) ζ u i j) U)
    (hNorm : ∀ y∈U,ζ y 0= -σ y)
    (hRank : ∀ y∈U,∀ i j,metricAnglePerturbation g θ y i j=
      writtenRankMetric (g θ) σ (writtenStationaryY (g θ)) ζ y i j)
    (hB : MetricJetAt (writtenZetaExterior ζ) x)
    (hQ : MetricJetAt (fun y=>(g θ y)⁻¹) x)
    (hNeg : ∀ᶠ y in 𝓝 x,(g θ y).det<0)
    (hMaxwell : ∀ i j k,exteriorDerivative (hodgeTwo (g θ) (writtenZetaExterior ζ)) x i j k=0)
    (jointΓ : ∀ a i j,ContDiffAt ℝ 2
      (fun p : ℝ×SpaceTimeModel=>christoffel (g p.1) p.2 a i j) (θ,x))
    (germΓ : ∀ᶠ y in 𝓝 x,∀ a i j,HasDerivAt (fun t=>christoffel (g t) y a i j)
      (covariantProductionConnectionAngle g θ y a i j) θ)
    (hJtor : ∀ᶠ y in 𝓝 x,∀ a i j,covariantProductionConnectionAngle g θ y a i j=
        covariantProductionConnectionAngle g θ y a j i)
    (hC : ∀ a i j,DifferentiableAt ℝ (fun u=>stationaryCField (g θ) ζ u a i j) x)
    (hE : ∀ a i j,DifferentiableAt ℝ (fun u=>stationaryEField (g θ) σ u a i j) x) :
    HasDerivAt (fun θ=>ricci (g θ) x b c)
      (rankOneRicciSlot (fun j=>ricci (g θ) x j 0) (ζ x) b c+
        actualAngularRicciResidual (g θ) ζ x b c) θ := by
  let p := g θ
  let C := stationaryCField p ζ
  let E := stationaryEField p σ
  let J := covariantProductionConnectionAngle g θ
  let H := writtenGamma p x
  let G : Cov₂ := fun i j=>((p x)⁻¹ : Matrix I I ℝ) i j
  let M := covDOne H (scalarOne σ x) (chartOnePartial (scalarOne σ) x)
  let Z := writtenZetaExterior ζ
  let B := writtenMatrix Z x
  let K : Cov₂ := fun i j=>2*writtenStationaryGradY p x i j
  have hMem (y : SpaceTimeModel) (hy : y∈U) : ∀ᶠ z in 𝓝 y,z∈U := hU.mem_nhds hy
  have hLp : ∀ᶠ y in 𝓝 x,IsUnit (p y).det := (hMem x hx).mono hInv
  have hp : MetricJetAt p x := fun i j=>(hgU i j x hx).differentiableAt (hU.mem_nhds hx)
  have hK (y : SpaceTimeModel) (hy : y∈U) (i j : I) : writtenStationaryGradY p y i j=
      -writtenStationaryGradY p y j i :=
    actual_writtenStationaryGradY_skew p y (hGeom y hy)
      (fun a b=>actual_translationInvariant_direction_zero _ _ U hU
        (statG a b) (hgU a b) y hy) i j
  have hSplit : ∀ᶠ y in 𝓝 x,∀ a i j,J y a i j=C y a i j+E y a i j := by
    apply actual_connectionAngle_true_split_germ g θ ζ σ x
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ⟨hGeom y hy,hInv y hy,fun i j=>(hgU i j y hy).differentiableAt (hU.mem_nhds hy),
      (hσ y hy).differentiableAt (by decide),fun i=>(hζU i y hy).differentiableAt (hU.mem_nhds hy),
      hK y hy,(hMem y hy).mono hRank⟩
  have hTrace : ∀ᶠ y in 𝓝 x,connectionTrace (J y)=scalarOne σ y := by
    apply actual_connectionAngle_trace_reads_normalization g θ ζ σ x hSplit
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ⟨hGeom y hy,hInv y hy,hK y hy,(hMem y hy).mono hNorm⟩
  have hDJ (a i j : I) : DifferentiableAt ℝ (fun y=>J y a i j) x := by
    have eq : (fun y=>J y a i j)=ᶠ[𝓝 x] (fun y=>C y a i j+E y a i j) :=
      hSplit.mono (fun _ h=>h a i j)
    exact (((hC a i j).add (hE a i j)).hasFDerivAt.congr_of_eventuallyEq eq).differentiableAt
  have hcurv := actual_covariant_Ricci_from_connection_germ g θ x b c jointΓ
    (actual_writtenGamma_torsion p x (hGeom x hx)) hJtor.self_of_nhds germΓ
  change HasDerivAt (fun t=>ricci (g t) x b c)
    (∑ i,(covDConnection H (J x) (chartConnJet J x) i i b c-
      covDConnection H (J x) (chartConnJet J x) c i b i)) θ at hcurv
  rw [Finset.sum_sub_distrib,actual_covConnection_trace_of_scalar p J σ x b c hTrace hJtor hDJ,
    actual_covariant_divergence_add_germ H J C E x b c hSplit hC hE] at hcurv
  have hCD := actual_written_stationaryC_divergence p ζ U hU x hx b c (hGeom x hx)
    statG statZ hgU hζU hΓU hS hp hB hQ hLp hNeg hMaxwell
  have hED := actual_written_stationaryE_divergence p σ x b c (hGeom x hx) hp hQ hLp (hσ x hx)
  have hSource : ∀ᶠ y in 𝓝 x,∀ j,chartPartial σ y j=Z y 0 j := by
    filter_upwards [hU.mem_nhds hx] with y hy
    intro j
    symm
    exact actual_normalized_stationary_zeta_contract ζ σ y
      (fun i=>actual_translationInvariant_direction_zero _ _ U hU
        (statZ i) (hζU i) y hy) ((hMem y hy).mono hNorm) j
  have hLap := actual_same_Maxwell_scalar_Laplacian p Z σ x (hGeom x hx) hp hB hQ hLp
    (Filter.Eventually.of_forall (actual_writtenZetaExterior_skew ζ)) hNeg hMaxwell hSource
  have hSymH := actual_scalar_covHessian_symmetric p σ x (hσ x hx) (hGeom x hx) c b
  change HasDerivAt (fun t=>ricci (g t) x b c)
    ((∑ i,covDConnection H (C x) (chartConnJet C x) i i b c)+
      (∑ i,covDConnection H (E x) (chartConnJet E x) i i b c)-M c b) θ at hcurv
  rw [hCD,hED] at hcurv
  change HasDerivAt (fun t=>ricci (g t) x b c)
    (rankOneRicciSlot (fun j=>ricci p x j 0) (ζ x) b c-
      (innerMixed G K B b c+innerMixed G K B c b)/2+
        (M b c-(∑ i,raise G (M i) i)/2*p x b c)-M c b) θ at hcurv
  change (∑ i,raise G (M i) i)= -(fullInner G K B)/2 at hLap
  change M c b=M b c at hSymH
  rw [hLap,hSymH] at hcurv
  convert hcurv using 1
  unfold actualAngularRicciResidual
  change _ + (-(innerMixed G K B b c+innerMixed G K B c b)/2+fullInner G K B/4*p x b c)=_
  ring

#print axioms actual_stationary_angular_Ricci
end
end EMClassification.Tod3.StationaryRicci

