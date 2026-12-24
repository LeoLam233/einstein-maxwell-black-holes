import integration_tod3.SpinActualThePhysicalOuterNativeMarkingAndTheSameRadialEstimatesGiveAllUnreflectedEscapeDensityAndAnnihilatorLimits
import integration_tod3.SpinActualTheTrueDistinguishedGrowingSpinorAndItsWeightedDiracErrorAreConstructedFromTheOriginalEndMetricJet
import integration_tod3.SpinActualOneGenuineCoordinateSeedConstructedWithItsWeightedDiracDerivativeAndZeroActualOriginalEndFluxes
import integration_tod3.SpinActualMarkedRegularizationIntegrable
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness SpinRegularization
  RestHarmonic SwitchedFlux PairedGeometry SpinWeak EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators NNReal Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  {A : ActualSpatialMetricAtlas M}


variable [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M] [PreconnectedSpace M]

theorem actual_spin_the_original_geometric_end_produces_the_true_growing_spinor_and_its_single_sequence_of_physical_cores_without_analytic_existence_or_boundary_flux_inputs
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (t R : M→ℝ) (Rc : Continuous R) (E Z : RestActualSpatialDivergenceField A)
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z) (ts : restActualSpatialWrittenSmooth A t)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (mark : ∀p y,y∈(A.chart p).target→F.coframe p=ᶠ[𝓝 y] fun z=>actualPhysicalOrientedSpinCoframe (G.sigma p) (A.metric p z))
    (curv : ∀p y,y∈(A.chart p).target→R ((A.chart p).symm y)=actualNativeFullScalarCurvature (A.metric p) y)
    (wc:Continuous (fun x=>defectWeight (G.S x) 1)) (dc:Continuous (fun x=>defectQuadratic (G.S x)))
    (V : ℝ) (endVol : ∀ (i : I) (k : ℕ),A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}
      ≤ENNReal.ofReal V)
    (inverse:∀j,ContMDiffOn CutModel CutModel ∞ (A.chart j).symm (A.chart j).target)
    (b R₀:ℝ) (native:∀i x,x∈D.tail i→2<D.depth i x→∃p,∃_:x∈(A.chart p).source,
      let d:=F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x); SpinClifford.dot d d≤b^2)
    (rp:0≤R₀) (bound:∀x,|R x|≤R₀) (tR:∀x,0≤t x ∧ t x≤1)
    (endBound:∀i,∃s c:ℝ,0≤c ∧ ∀x∈D.tail i,s≤D.depth i x→|E.pairing D.height x|≤c ∧ |Z.pairing D.height x|≤c)
    (p:M) (i:I) (T:D.tail i⊆(A.chart p).source)
    (Λ:M→ℝ) (Ls:restActualSpatialWrittenSmooth A Λ) (positive:∀x,0<Λ x)
    (Rcut K:ℝ) (kn:0≤K)
    (rad:∀ᶠx in D.markedEndFilter i,‖A.chart p x‖=Real.exp (D.height x))
    (outer:∀y:SpaceModel,Rcut≤‖y‖→y∈(A.chart p).target ∧ (A.chart p).symm y∈D.tail i ∧ D.depth i ((A.chart p).symm y)=Real.log ‖y‖)
    (price:∀y:SpaceModel,Rcut≤‖y‖→|actualNativeElectricCoefficient (A.metric p) (actualPhysicalTransportNativeEPlus E Z p) y y/2-1|≤K*((1+Real.log ‖y‖)/‖y‖))
    (scaled:∀z:ℝ→SpaceModel,(∀ᶠr in atTop,‖z r‖=r)→Tendsto (fun r=>r^2 • A.metric p (z r)) atTop (𝓝 1))
    (lc:∀z:ℝ→SpaceModel,(∀ᶠr in atTop,‖z r‖=r)→Tendsto (fun r=>Λ ((A.chart p).symm (z r))/r) atTop (𝓝 1))
    (k C:ℝ) (kp:0<k) (cp:0≤C)
    (near:Tendsto (fun x j m=>nativeSpinConformalMetric (A.metric p) (Λ ∘ (A.chart p).symm) (A.chart p x) j m)
      (D.markedEndFilter i) (𝓝 actualSpinIdentitySlots))
    (jet:∀ᶠx in D.markedEndFilter i,(Λ x)^2*actualNativeMetricAxisJetCost (nativeSpinConformalMetric (A.metric p) (Λ ∘ (A.chart p).symm)) (A.chart p x)≤C*Real.exp (-k*D.height x))
    (side:∀ᶠx in D.markedEndFilter i,t x≤4/5) (H B₀:ℝ) (b₀:0≤B₀):
    let d:=fun x=>actualNativeFrameD (A.metric p) (D.height ∘ (A.chart p).symm) (A.chart p x)
    let a:=fun x=>dot (d x) (actualNativeFrameD (A.metric p) (Λ ∘ (A.chart p).symm) (A.chart p x))
    (∀ᶠx in D.markedEndFilter i,|a x/Λ x|≤H ∧ dot (d x) (d x)≤B₀^2) →
    Tendsto (fun x=>Λ x*(E.pairing D.height x-Z.pairing D.height x/2)-a x) (D.markedEndFilter i) (𝓝 0) →
    ∃(ψ₀:∀x,F.PhysicalFiber x) (W:ActualOneOriginalGrowingDiracSequence F),F.SmoothSection ψ₀ ∧
      F.sectionSupport ψ₀⊆D.tail i ∧ (∀ᶠx in D.markedEndFilter i,F.squaredNorm (ψ₀ x)=(Λ x)^2) ∧
      W.τ=actualOriginalGrowingTau D ∧
      (∀n,∃η:∀x,F.PhysicalFiber x,F.SmoothSection η ∧ IsCompact (F.sectionSupport η) ∧ W.ψ n=F.sectionAdd ψ₀ η) ∧
      (∀n j,∀ᶠx in D.markedEndFilter j,W.ψ n x=ψ₀ x ∧ F.physicalDirac (W.ψ n) x=F.physicalDirac ψ₀ x) ∧
      ∀x,Nonempty (ActualOneOriginalDiracSequenceCoreAt F W G.S (actualPhysicalTransportNativeEPlus E Z) x):=by
  intro d a db flux
  obtain ⟨B⟩:=A.actual_spin_borel_partition_nonempty
  let ell:=Λ ∘ (A.chart p).symm
  have rows (y:SpaceModel) (hy:y∈(A.chart p).target) (j m:Ix3):A.metric p y j m=A.metric p y m j:=congrFun (congrFun (sym p y hy) m) j
  obtain ⟨ψ,ss,supp,srcI,trace,rim⟩:=actual_spin_the_one_chosen_growing_spinor_has_all_its_true_native_source_and_rim_data_from_the_original_coordinate_fields_only D F B t R E Z G ts sym pos tr sm mark V endVol inverse tR endBound p i T Λ Ls positive Rcut rad outer lc k C kp cp near jet side H B₀ b₀ db flux
  obtain ⟨Rays,map,_,box,tag,growth,elec,ei,paid⟩:=actual_spin_on_the_one_true_original_end_the_radial_metric_and_physical_electric_estimates_generate_all_genuine_anchoring_rays_and_their_exact_marked_depth D p i Λ E Z rows (pos p) Rcut K kn ell
    (fun y hy=>⟨(outer y hy).1,(outer y hy).2.1,(outer y hy).2.2,rfl⟩) price scaled lc
  have lim:=actual_spin_the_scaled_original_metric_and_one_pointwise_radial_Maxwell_estimate_give_the_two_actual_physical_annihilator_limits (A.metric p) (fun y=>actualNativeElectricCoefficient (A.metric p) (actualPhysicalTransportNativeEPlus E Z p) y y) Rcut K scaled price
  obtain ⟨W,tt,eta,germs,cores⟩:=actual_spin_one_real_seed_and_its_uncorrected_original_flux_make_the_full_actual_Dirac_sequence_and_all_its_physical_cores
    D F compatible t R Rc E Z G ts sym pos tr sm mark curv wc dc V endVol B inverse b R₀ native rp bound tR endBound ψ ss srcI
    (D.actual_marked_physical_regularization_density_integrable F inverse b V native endVol) p i Rays map (fun y h=>(box y h).1) (fun y h=>(box y h).2.1) (fun z r=>(lim z r).1) (fun z r=>(lim z r).2) Λ tag trace growth _ ei paid (fun y h=>(box y h).2.2) elec rim
  exact ⟨ψ,W,ss,supp,trace,tt,eta,germs,cores⟩

#print axioms actual_spin_the_original_geometric_end_produces_the_true_growing_spinor_and_its_single_sequence_of_physical_cores_without_analytic_existence_or_boundary_flux_inputs
end
end EMClassification.Tod3.SpinEnd