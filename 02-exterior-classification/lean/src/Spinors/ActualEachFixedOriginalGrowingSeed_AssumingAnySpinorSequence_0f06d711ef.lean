import integration_tod3.SpinActualOneClosedOriginalMaxwellSpinFluxAccountBuildsEveryLocalDiracReceiptFromTheSameGlobalPhysicalSectionSequence
import integration_tod3.SpinActualCompactCorrectionsLeaveTheCompleteOriginalDiracAndMaxwellEndFluxUnchangedOnEveryMarkedTail
import integration_tod3.SpinActualUnreflectedDiracTheorem
import integration_tod3.SpinActualSameGrowingBookCoreMassRegistered
import integration_tod3.SpinActualOriginalAnnulusCoreWindows
import integration_tod3.RecoveryActualOuterChordEstimate

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness SpinRegularization
  RestHarmonic SwitchedFlux PairedGeometry SpinWeak EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators NNReal Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 17200000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  {A : ActualSpatialMetricAtlas M}

def actualOriginalGrowingEpsilon (n:ℕ):ℝ:=((n:ℝ)+1)⁻¹

def actualOriginalGrowingTau (D:ActualSpinEndHeightCover M I) (n:ℕ) (x:M):ℝ:=actualOriginalGrowingEpsilon n*(D.markedWeight x:ℝ)

theorem actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive (D:ActualSpinEndHeightCover M I) (n:ℕ) (x:M):
    0<actualOriginalGrowingTau D n x:=by
  have h:0<actualOriginalGrowingEpsilon n:=by unfold actualOriginalGrowingEpsilon;positivity
  exact mul_pos h (D.actual_marked_seed_weight_at_most_one x).1

theorem actual_spin_the_original_growing_weight_is_smooth_in_the_same_physical_metric_coordinates
    (D:ActualSpinEndHeightCover M I) (inverse:∀j,ContMDiffOn CutModel CutModel ∞ (A.chart j).symm (A.chart j).target)
    (n:ℕ):ActualC30RMarkedSpinLift.SmoothRealScalar A (actualOriginalGrowingTau D n):=by
  intro j
  exact contDiffOn_const.mul ((D.markedWeight_written_smooth inverse) j)

variable [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [IsManifold CutModel ∞ M] [T2Space M] [LocallyCompactSpace M] [NormalSpace M] [SigmaCompactSpace M] [PreconnectedSpace M]

theorem actual_spin_one_real_seed_and_its_uncorrected_original_flux_make_the_full_actual_Dirac_sequence_and_all_its_physical_cores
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
    (B:ActualSpinBorelPartition A) (inverse:∀j,ContMDiffOn CutModel CutModel ∞ (A.chart j).symm (A.chart j).target)
    (b R₀:ℝ) (native:∀i x,x∈D.tail i→2<D.depth i x→∃p,∃_:x∈(A.chart p).source,
      let d:=F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x); SpinClifford.dot d d≤b^2)
    (rp:0≤R₀) (bound:∀x,|R x|≤R₀) (tR:∀x,0≤t x ∧ t x≤1)
    (endBound:∀i,∃s c:ℝ,0≤c ∧ ∀x∈D.tail i,s≤D.depth i x→|E.pairing D.height x|≤c ∧ |Z.pairing D.height x|≤c)
    (ψ₀:∀x,F.PhysicalFiber x) (S₀:F.SmoothSection ψ₀)
    (seed:MemLp (B.readHilbert F (F.physicalDirac ψ₀)) 2 (SpinWeightedMeasure A.volume (fun x=>(D.markedWeight x)⁻¹)))
    (ΛI:Integrable (D.markedPhysicalRegularizationDensity F) A.volume)
    (p:M) (i:I) (C:ActualMarkedOneSidedRays (A:=A) D univ (actualPhysicalTransportNativeEPlus E Z) GraphUnitSphere actualSpinAngularMeasure)
    (Cmap:C.map=actualMarkedPolarRayMap A p)
    (target:∀y:SpaceModel,Real.exp C.s₀≤‖y‖→y∈(A.chart p).target)
    (height:∀y:SpaceModel,Real.exp C.s₀≤‖y‖→D.height ((A.chart p).symm y)=Real.log ‖y‖)
    (density:∀z:ℝ→SpaceModel,(∀ᶠ r in atTop,‖z r‖=r)→Tendsto (fun r=>r^3*actualHorizontalChartDensity (A.metric p) (z r)) atTop (𝓝 1))
    (far:∀z:ℝ→SpaceModel,(∀ᶠ r in atTop,‖z r‖=r)→Tendsto (fun r=>actualNativeElectricCoefficient (A.metric p) (actualPhysicalTransportNativeEPlus E Z p) (z r) (z r)) atTop (𝓝 2))
    (Λ:M→ℝ) (tag:∀a,∀ᶠ t in atTop,C.map (a,t)∈D.tail i ∧ D.depth i (C.map (a,t))=t)
    (square:∀ᶠ x in D.markedEndFilter i,F.squaredNorm (ψ₀ x)=(Λ x)^2)
    (growth:∀a,Tendsto (fun t=>Λ (C.map (a,t))*Real.exp (-t)) atTop (𝓝 1))
    (K₀:ℝ) (ei:∀a,IntegrableOn (fun t=>C.electric a t-1) (Ici C.s₀))
    (paid:∀a,(∫t in Ici C.s₀,|C.electric a t-1|)≤K₀)
    (slots:∀y:SpaceModel,Real.exp C.s₀≤‖y‖→∀j k,|(‖y‖^2 • A.metric p y) j k|≤2)
    (electric:∀a t,C.s₀≤t→let y:=actualSpinPolarLog (a,t);actualNativeElectricCoefficient (A.metric p) (actualPhysicalTransportNativeEPlus E Z p) y y=2*C.electric a t)
    (rim:∀n j,Tendsto (actualOneOriginalGrowingEndRim F (actualOriginalGrowingTau D n) t E Z
      (actual_spin_the_original_growing_weight_is_smooth_in_the_same_physical_metric_coordinates D inverse n)
      (actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive D n) ts sm sym tr ψ₀ S₀ D.height) (D.markedEndFilter j) (𝓝 0)):
    ∃W:ActualOneOriginalGrowingDiracSequence F,W.τ=actualOriginalGrowingTau D ∧
      (∀n,∃η:∀x,F.PhysicalFiber x,F.SmoothSection η ∧ IsCompact (F.sectionSupport η) ∧ W.ψ n=F.sectionAdd ψ₀ η) ∧
      (∀n j,∀ᶠ x in D.markedEndFilter j,W.ψ n x=ψ₀ x ∧ F.physicalDirac (W.ψ n) x=F.physicalDirac ψ₀ x) ∧
      ∀x,Nonempty (ActualOneOriginalDiracSequenceCoreAt F W G.S (actualPhysicalTransportNativeEPlus E Z) x):=by
  let τ:=actualOriginalGrowingTau D
  let τs:=actual_spin_the_original_growing_weight_is_smooth_in_the_same_physical_metric_coordinates D inverse
  let τp:=actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive D
  have τc (n:ℕ):Continuous (τ n):=(NNReal.continuous_coe.comp D.markedWeight_continuous).const_mul _
  have rows (j:M) (y:SpaceModel) (hy:y∈(A.chart j).target) (a b:Ix3):A.metric j y a b=A.metric j y b a:=congrFun (congrFun (sym j y hy) b) a
  have ss (j:M) (y:SpaceModel) (hy:y∈(A.chart j).target):F.coframe j y=actualPhysicalOrientedSpinCoframe (G.sigma j) (A.metric j y):=(mark _ _ hy).eq_of_nhds
  have dense:=actual_unreflected_Dirac_dense_from_same_original_fields D F B inverse sm b V native endVol R Rc R₀ rp bound
    (fun j _=>G.sigma j) (fun j _ _=>by rcases G.sign j with h|h <;> rw [h] <;> norm_num) (fun _ _ _=>Filter.EventuallyEq.rfl) ss rows pos
    E Z p (Real.exp C.s₀) target height density far (endUnitAxis 0) (Recovery.actual_recovery_end_axis_norm 0) t ts tR G (fun _=>rfl) compatible endBound
  obtain ⟨η,ηs,Ψ,tails,srcI,_,srcL⟩:=D.actual_growing_corrected_sequence_pays_its_own_folded_book_source F B inverse sm dense ψ₀ S₀ seed R Rc R₀ rp bound ΛI
  let ψ:=fun n=>F.sectionAdd ψ₀ (η n)
  let v:=fun n=>F.markedPhysicalSpinRegularizer (τ n) (ψ n)
  have vs (n:ℕ):restActualSpatialWrittenSmooth A (v n):=(F.actual_marked_positive_regularizer_written_smooth (τ n) (ψ n) (τs n) (τp n) (Ψ n)).1
  have endFlux (n:ℕ) (j:I):Tendsto (actualOneOriginalGrowingEndRim F (τ n) t E Z (τs n) (τp n) ts sm sym tr (ψ n) (Ψ n) D.height) (D.markedEndFilter j) (𝓝 0):=
    (rim n j).congr' (actual_spin_a_compact_correction_agrees_with_all_true_unchanged_seed_rims_near_every_original_end D F (τ n) t E Z (τs n) (τp n) ts sm sym tr ψ₀ (η n) S₀ (ηs n).1 (Ψ n) (ηs n).2 j).symm
  have origin (j:M):F.coframe j=ᶠ[𝓝 (A.chart j j)] fun y=>actualPhysicalOrientedSpinCoframe (G.sigma j) (A.metric j y):=mark _ _ ((A.chart j).map_source (A.memSource j))
  obtain ⟨pi,controls,_,limit⟩:=D.actual_unreflected_growing_one_source_produces_true_book_budget F compatible t R Rc E Z G ts sym pos tr sm origin V endVol τ τs τc τp ψ Ψ srcI srcL endFlux
  let q:=fun n=>actualPhysicalTransportSquare (v n) E Z
  have qI (n:ℕ):Integrable (q n) A.volume:=(pi n).2.mono' (actual_physicalTransportSquare_continuous (v n) (vs n) E Z).aestronglyMeasurable (ae_of_all _ (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (controls n x).1];exact (controls n x).2.1))
  have qL:Tendsto (fun n=>∫x,q n x ∂A.volume) atTop (𝓝 0):=by
    apply squeeze_zero (fun n=>integral_nonneg (fun x=>(controls n x).1)) _ limit
    exact fun n=>integral_mono (qI n) (pi n).2 (fun x=>(controls n x).2.1)
  let shell:=actualRegisteredClosedLogAnnulus A p C.s₀
  have comp:IsCompact shell:=actual_registered_closed_log_annulus_compact A p C.s₀ target
  have tail (y:SpaceModel) (hl:Real.exp C.s₀≤‖y‖):y∈A.halfWrittenTarget univ p:=⟨target y hl,Set.mem_univ _⟩
  have ec (j:Ix3):ContinuousOn (fun y=>actualPhysicalTransportNativeEPlus E Z p y j) (A.halfWrittenTarget univ p):=
    (actual_spin_the_native_paired_electric_coefficient_of_the_two_true_divergence_fields_is_smooth_in_every_spatial_chart E Z p (rows p) (pos p) j).continuousOn.mono (fun _ h=>h.1)
  have anchor:=C.actual_own_folded_growth_forces_true_fixed_core_mass p i Cmap MeasurableSet.univ shell comp.measurableSet
    (comp.closure) (fun a t ht=>Cmap ▸ actual_registered_log_shell_reads_inside_its_closed_annulus A p C.s₀ a t ht) F ψ₀ ψ Ψ inverse Λ tag
    (fun n=>(tails n i).mono (fun _ h=>h.1)) square growth K₀ ei paid tail ec (rows p) (pos p) slots electric q
    (fun n x _=>(controls n x).1) (fun n=>(qI n).integrableOn) (by simpa only [Measure.restrict_univ] using qL) (by
      intro n y hy
      let x:=(A.chart p).symm y
      have hx:x∈(A.chart p).source:=(A.chart p).map_target hy.1
      have h:=actual_physicalTransportSquare_from_native_frame (v n) (vs n) E Z p x hx
        (rows p _ ((A.chart p).map_source hx)) (pos p _ ((A.chart p).map_source hx))
      dsimp only at h
      rw [show (A.chart p) x=y from (A.chart p).right_inv hy.1] at h
      exact h)
  obtain ⟨W,ws,wt,_,cores⟩:=actual_spin_one_and_the_same_true_unreflected_Maxwell_and_Dirac_account_generates_every_original_local_estimate_on_the_complete_curved_atlas D F compatible t R Rc E Z G ts sym pos tr sm mark curv isPreconnected_univ shell comp wc dc V endVol τ τs τc τp ψ Ψ srcI srcL endFlux anchor
  exact ⟨W,wt,(fun n=>⟨η n,(ηs n).1,(ηs n).2,congrFun ws n⟩),(fun n j=>by rw [ws];exact tails n j),cores⟩

#print axioms actual_spin_one_real_seed_and_its_uncorrected_original_flux_make_the_full_actual_Dirac_sequence_and_all_its_physical_cores
end
end EMClassification.Tod3.SpinEnd