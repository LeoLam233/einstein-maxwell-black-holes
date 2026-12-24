import integration_tod3.SpinActualThePhysicalOuterNativeMarkingAndTheSameRadialEstimatesGiveAllUnreflectedEscapeDensityAndAnnihilatorLimits
import integration_tod3.SpinActualTheTrueDistinguishedGrowingSpinorAndItsWeightedDiracErrorAreConstructedFromTheOriginalEndMetricJet

import integration_tod3.SpinActualMarkedRegularizationIntegrable
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness SpinRegularization
  RestHarmonic SwitchedFlux PairedGeometry SpinWeak EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators NNReal Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  {A : ActualSpatialMetricAtlas M}


variable [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M]

theorem actual_spin_the_one_chosen_growing_spinor_has_all_its_true_native_source_and_rim_data_from_the_original_coordinate_fields_only
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (B:ActualSpinBorelPartition A)
    (t R : M→ℝ) (E Z : RestActualSpatialDivergenceField A)
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z) (ts : restActualSpatialWrittenSmooth A t)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (mark : ∀p y,y∈(A.chart p).target→F.coframe p=ᶠ[𝓝 y] fun z=>actualPhysicalOrientedSpinCoframe (G.sigma p) (A.metric p z))
    (V : ℝ) (endVol : ∀ (i : I) (k : ℕ),A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}
      ≤ENNReal.ofReal V)
    (inverse:∀j,ContMDiffOn CutModel CutModel ∞ (A.chart j).symm (A.chart j).target)
    (tR:∀x,0≤t x ∧ t x≤1)
    (endBound:∀i,∃s c:ℝ,0≤c ∧ ∀x∈D.tail i,s≤D.depth i x→|E.pairing D.height x|≤c ∧ |Z.pairing D.height x|≤c)
    (p:M) (i:I) (T:D.tail i⊆(A.chart p).source)
    (Λ:M→ℝ) (Ls:restActualSpatialWrittenSmooth A Λ) (positive:∀x,0<Λ x)
    (Rcut:ℝ)
    (rad:∀ᶠx in D.markedEndFilter i,‖A.chart p x‖=Real.exp (D.height x))
    (outer:∀y:SpaceModel,Rcut≤‖y‖→y∈(A.chart p).target ∧ (A.chart p).symm y∈D.tail i ∧ D.depth i ((A.chart p).symm y)=Real.log ‖y‖)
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
    ∃(ψ:∀x,F.PhysicalFiber x) (ss:F.SmoothSection ψ),F.sectionSupport ψ⊆D.tail i ∧
      MemLp (B.readHilbert F (F.physicalDirac ψ)) 2 (SpinWeightedMeasure A.volume (fun x=>(D.markedWeight x)⁻¹)) ∧
      (∀ᶠx in D.markedEndFilter i,F.squaredNorm (ψ x)=(Λ x)^2) ∧
      ∀n j,Tendsto (actualOneOriginalGrowingEndRim F (actualOriginalGrowingTau D n) t E Z
      (actual_spin_the_original_growing_weight_is_smooth_in_the_same_physical_metric_coordinates D inverse n)
      (actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive D n) ts sm sym tr ψ ss D.height) (D.markedEndFilter j) (𝓝 0):=by
  intro d a db flux
  let ell:=Λ ∘ (A.chart p).symm
  let R₁:=max Rcut (Real.exp 2)
  have rr:Rcut≤R₁:=le_max_left _ _
  have en:∀ᶠx in D.markedEndFilter i,x∈D.tail i:=(D.eventually_on_same_marked_end i _).2 ⟨0,fun _ hx _=>hx⟩
  have lcEq:∀ᶠx in D.markedEndFilter i,ell (A.chart p x)=Λ x:=en.mono (fun x hx=>congrArg Λ ((A.chart p).left_inv (T hx)))
  obtain ⟨_,dep,grows⟩:=actual_spin_the_native_unbounded_original_radius_forces_the_physical_lapse_to_grow_on_the_whole_selected_end_filter D i p Λ T rad R₁ lc
  have elevated (y:SpaceModel) (h:R₁≤‖y‖):y∈(A.chart p).target ∧ (A.chart p).symm y∈D.tail i ∧ 1<D.depth i ((A.chart p).symm y):=by
    obtain ⟨ht,hj,hg⟩:=outer y (rr.trans h)
    refine ⟨ht,hj,?_⟩
    rw [hg]
    have lo:Real.exp 2≤‖y‖:=(le_max_right _ _).trans h
    have le:2≤Real.log ‖y‖:=by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) lo
    linarith only [le]
  have rows (y:SpaceModel) (hy:y∈(A.chart p).target) (j m:Ix3):A.metric p y j m=A.metric p y m j:=congrFun (congrFun (sym p y hy) m) j
  have jtrue:∀ᶠx in D.markedEndFilter i,(ell (A.chart p x))^2*actualNativeMetricAxisJetCost (nativeSpinConformalMetric (A.metric p) ell) (A.chart p x)≤C*Real.exp (-k*D.height x):=by
    filter_upwards [lcEq,jet] with x eq j;rw [eq];exact j
  let ψ:=F.testInsertedFromRealChart p (fun y=>nativeSpinQAction (actualSpinSignQuaternion (G.sigma p)) (actualNativeGrowingSpinCut (ActualC30RMarkedSpinLift.actualGrowingEndCoordinateCutoff R₁) ell y))
  obtain ⟨ss,supp,srcI,sq,rate⟩:=actual_spin_the_true_native_cutoff_growing_spinor_has_the_required_weighted_source_and_exact_asymptotic_physical_trace_from_the_same_original_metric_jet D F B p i (G.sigma p) R₁ (G.sign p) ell (Ls p) (fun y _=>positive _) rows (pos p) (mark p) sm T elevated dep near k C V kp cp jtrue endVol
  have trace:∀ᶠx in D.markedEndFilter i,F.squaredNorm (ψ x)=(Λ x)^2:=by
    filter_upwards [sq,lcEq] with x s ee;exact s.trans (congrArg (fun r:ℝ=>r^2) ee)
  obtain ⟨u,_,du⟩:=rate
  have ends (j:I):∃c:ℝ,0≤c ∧ ∀ᶠx in D.markedEndFilter j,|E.pairing D.height x|≤c ∧ |Z.pairing D.height x|≤c:=by
    obtain ⟨s,c,cz,bud⟩:=endBound j
    exact ⟨c,cz,(D.eventually_on_same_marked_end j _).2 ⟨s,bud⟩⟩
  have rim:=actual_spin_in_the_original_one_ended_growing_test_all_other_tails_have_zero_spin_current_and_the_distinguished_one_is_purely_the_actual_Maxwell_radial_error D F E Z inverse t ts tR sm sym pos tr i p T (G.sigma p) (G.sign p) (mark p) ψ ss supp Λ Ls grows trace k u kp du side ends H B₀ b₀ db flux
  exact ⟨ψ,ss,supp,srcI,trace,rim⟩
#print axioms actual_spin_the_one_chosen_growing_spinor_has_all_its_true_native_source_and_rim_data_from_the_original_coordinate_fields_only
end
end EMClassification.Tod3.SpinEnd