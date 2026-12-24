import integration_tod3.SpinActualTheOnePositivePhysicalSeedLosesEveryNativeDiagonalRimUsingOnlyTheOriginalFaradayPairings
import integration_tod3.SpinActualTheTrueDistinguishedGrowingSpinorAndItsWeightedDiracErrorAreConstructedFromTheOriginalEndMetricJet
import integration_tod3.SpinActualRescalingOnlyTheTestSpinorRestoresTheTruePhysicalMassUnitAmplitudeInTheOriginalMetricAndPreservesAllWeightedErrors
import integration_tod3.SpinActualThePhysicalOuterNativeMarkingAndTheSameRadialEstimatesGiveAllUnreflectedEscapeDensityAndAnnihilatorLimits

/-!
The test is constructed in the existing ADM spin chart of the actual
double, with support in the original end only. Its amplitude is
calibrated by the original mass. The reciprocal Ernst height need be
smooth only in this ADM chart; positive continuation to the copied
half is never used. Its physical Dirac source and original diagonal
rim use exactly the same spin section.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak
  SwitchedFlux SpinRegularization
open scoped Topology ContDiff Matrix Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M] {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_one_true_ADM_conformal_jet_and_its_original_Maxwell_error_produce_the_mass_calibrated_growing_seed_its_weighted_source_and_every_original_rim
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A) (B : ActualSpinBorelPartition A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (t : M→ℝ)
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (tR : ∀ x∈U,0≤t x ∧ t x≤1)
    (p : M) (i : I) (hp : D.tail i⊆(A.chart p).source) (iU : D.tail i⊆U)
    (σ : ℝ) (hs : σ=1 ∨ σ= -1)
    (mark : ∀ y∈(A.chart p).target,F.coframe p=ᶠ[𝓝 y](fun w=>actualPhysicalOrientedSpinCoframe σ (A.metric p w)))
    (Λ : M→ℝ) (Ls : ContDiffOn ℝ ∞ (Λ ∘ (A.chart p).symm) (A.chart p).target)
    (Lp : ∀ y∈(A.chart p).target, 0<Λ ((A.chart p).symm y))
    (μ : ℝ) (mp : 0<μ) (Rc k C V : ℝ) (kp : 0<k) (C₀ : 0≤C)
    (rad : ∀ᶠ x in D.markedEndFilter i,‖A.chart p x‖=Real.exp (D.height x))
    (outer : ∀ y : SpaceModel,Rc≤‖y‖→y∈(A.chart p).target ∧
      (A.chart p).symm y∈D.tail i ∧ D.depth i ((A.chart p).symm y)=Real.log ‖y‖)
    (lc : ∀ y : ℝ→SpaceModel,(∀ᶠr in atTop,‖y r‖=r)→
      Tendsto (fun r=>Λ ((A.chart p).symm (y r))/r) atTop (𝓝 μ⁻¹))
    (metric : Tendsto (fun x a b=>nativeSpinConformalMetric (A.metric p)
      (Λ ∘ (A.chart p).symm) (A.chart p x) a b) (D.markedEndFilter i) (𝓝 actualSpinIdentitySlots))
    (jet : ∀ᶠx in D.markedEndFilter i,(Λ x)^2*actualNativeMetricAxisJetCost
      (nativeSpinConformalMetric (A.metric p) (Λ ∘ (A.chart p).symm)) (A.chart p x)
      ≤ C*Real.exp (-k*D.height x))
    (endVol : ∀ (j : I) (n : ℕ),A.volume {x : M | x∈D.tail j ∧ D.depth j x∈Icc (n:ℝ) ((n:ℝ)+1)}
      ≤ ENNReal.ofReal V)
    (side : ∀ᶠ x in D.markedEndFilter i,t x≤4/5)
    (endBounds : ∀ j,∃ c : ℝ,0≤c ∧ ∀ᶠx in D.markedEndFilter j,∀h : x∈U,
      |E.pairing (D.height ∘ Subtype.val) ⟨x,h⟩|≤c ∧
      |Z.pairing (D.height ∘ Subtype.val) ⟨x,h⟩|≤c)
    (H Cᵣ : ℝ) (Cᵣ₀ : 0≤Cᵣ) :
    let E₀ := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E (fun _=>0)
    let Z₀ := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z (fun _=>0)
    let d := fun x=>actualNativeFrameD (A.metric p) (D.height ∘ (A.chart p).symm) (A.chart p x)
    let a := fun x=>dot (d x) (actualNativeFrameD (A.metric p) (Λ ∘ (A.chart p).symm) (A.chart p x))
    (∀ᶠx in D.markedEndFilter i,|a x/Λ x|≤H ∧ dot (d x) (d x)≤Cᵣ^2) →
    Tendsto (fun x=>Λ x*(actualDoubleSwitchedPairing (A:=A) E₀ D.height x -
      actualDoubleSwitchedPairing (A:=A) Z₀ D.height x/2)-a x) (D.markedEndFilter i) (𝓝 0) →
    ∃ (ψ₀ : ∀x,F.PhysicalFiber x) (S₀ : F.SmoothSection ψ₀),
      F.sectionSupport ψ₀⊆D.tail i ∧
      MemLp (B.readHilbert F (F.physicalDirac ψ₀)) 2
        (SpinWeightedMeasure A.volume (fun x=>(D.markedWeight x)⁻¹)) ∧
      (∀ᶠ x in D.markedEndFilter i,F.squaredNorm (ψ₀ x)=(μ*Λ x)^2) ∧
      ∀ n j,(∀ᶠ x in D.markedEndFilter j,x∈U) →
        Tendsto (actualOneNativeDiagonalGrowingRim F (actualOriginalGrowingTau D n) t D.height E₀ Z₀
          (actual_spin_the_original_growing_weight_is_smooth_in_the_same_physical_metric_coordinates D inverse n)
          (actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive D n)
          sm sym ψ₀ S₀) (D.markedEndFilter j) (𝓝 0) := by
  classical
  intro E₀ Z₀ d a db flux
  let ℓ := Λ ∘ (A.chart p).symm
  let Q := fun x=>μ*Λ x
  let R := max Rc (Real.exp 2)
  have tail : ∀ᶠ x in D.markedEndFilter i,x∈D.tail i :=
    (D.eventually_on_same_marked_end i _).2 ⟨0,fun _ hx _=>hx⟩
  have lcQ (y : ℝ→SpaceModel) (yr : ∀ᶠr in atTop,‖y r‖=r) :
      Tendsto (fun r=>Q ((A.chart p).symm (y r))/r) atTop (𝓝 1) := by
    simpa only [Q,mul_div_assoc,mul_inv_cancel₀ mp.ne'] using (lc y yr).const_mul μ
  obtain ⟨esc,dep,grow⟩ := actual_spin_the_native_unbounded_original_radius_forces_the_physical_lapse_to_grow_on_the_whole_selected_end_filter
    D i p Q hp rad R lcQ
  have Lfig : ∀ᶠx in D.markedEndFilter i,ℓ (A.chart p x)=Λ x :=
    tail.mono fun x hx=>congrArg Λ ((A.chart p).left_inv (hp hx))
  have scale : Tendsto (fun x=>Λ x/‖A.chart p x‖) (D.markedEndFilter i) (𝓝 μ⁻¹) := by
    apply (actual_spin_every_escaping_original_coordinate_path_inherits_the_same_limit_as_the_genuine_moving_ADM_spheres
      ℓ μ⁻¹ lc (A.chart p) esc).congr'
    filter_upwards [Lfig] with x h
    rw [h]
  have outer' (y : SpaceModel) (hy : R≤‖y‖) :
      y∈(A.chart p).target ∧ (A.chart p).symm y∈D.tail i ∧ 1<D.depth i ((A.chart p).symm y) := by
    obtain ⟨a,b,c⟩ := outer y ((le_max_left _ _).trans hy)
    refine ⟨a,b,?_⟩
    rw [c]
    have h : (2:ℝ)≤Real.log ‖y‖ := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (2:ℝ)) ((le_max_right Rc (Real.exp 2)).trans hy)
    linarith only [h]
  have rows (y : SpaceModel) (hy : y∈(A.chart p).target) (j m : Ix3) :
      A.metric p y j m=A.metric p y m j := congrFun (congrFun (sym p y hy) m) j
  have jet' : ∀ᶠ x in D.markedEndFilter i,
      (ℓ (A.chart p x))^2*actualNativeMetricAxisJetCost
        (nativeSpinConformalMetric (A.metric p) ℓ) (A.chart p x)≤C*Real.exp (-k*D.height x) := by
    filter_upwards [Lfig,jet] with x h j
    rw [h]
    exact j
  let ψ := F.testInsertedFromRealChart p (fun y=>nativeSpinQAction (actualSpinSignQuaternion σ)
    (actualNativeGrowingSpinCut (ActualC30RMarkedSpinLift.actualGrowingEndCoordinateCutoff R) ℓ y))
  have budget := actual_spin_the_true_native_cutoff_growing_spinor_has_the_required_weighted_source_and_exact_asymptotic_physical_trace_from_the_same_original_metric_jet
    D F B p i σ R hs ℓ Ls Lp rows (pos p) mark sm hp outer' dep metric k C V kp C₀ jet' endVol
  obtain ⟨S,supp,Sdir,trace,u,_,rate⟩ := budget
  have ψS : F.SmoothSection ψ := S
  have trace' : ∀ᶠx in D.markedEndFilter i,F.squaredNorm (ψ x)=(Λ x)^2 := by
    filter_upwards [trace,Lfig] with x h g
    exact h.trans (congrArg (fun r : ℝ=>r^2) g)
  have mass := actual_spin_the_single_real_unscaled_metric_keeps_the_true_weighted_Dirac_source_the_native_seed_trace_and_all_escaping_physical_rays_in_the_mass_units_of_H
    F B _ ψ ψS Sdir Λ (fun x=>‖A.chart p x‖) D.height μ mp u k trace' rate scale
  obtain ⟨S₀,supp₀,src,trQ,err,_⟩ := mass
  let P := F.sectionScale μ ψ
  have inP : F.sectionSupport P⊆D.tail i := supp₀.trans supp
  have dec : Tendsto (fun x=>-k*D.height x) (D.markedEndFilter i) atBot := by
    apply tendsto_atBot.mpr
    intro w
    filter_upwards [(actual_spin_the_true_total_height_escapes_on_each_individual_original_end D i).eventually_ge_atTop (-w/k)] with x hx
    have q := (div_le_iff₀ kp).mp hx
    linarith only [q]
  have err0 : Tendsto (fun x=>Real.sqrt (F.squaredNorm (F.physicalDirac P x))) (D.markedEndFilter i) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Function.comp_apply,mul_zero] using (Real.tendsto_exp_atBot.comp dec).const_mul (μ*u))
      (Eventually.of_forall fun _=>Real.sqrt_nonneg _)
    exact err
  have Qs : ContDiffOn ℝ ∞ (Q ∘ (A.chart p).symm) (A.chart p).target :=
    contDiffOn_const.mul Ls
  let aQ := fun x=>dot (d x) (actualNativeFrameD (A.metric p) (Q ∘ (A.chart p).symm) (A.chart p x))
  have Qa : ∀ᶠ x in D.markedEndFilter i,aQ x=μ*a x := by
    filter_upwards [tail] with x hx
    let y := A.chart p x
    have yT : y∈(A.chart p).target := (A.chart p).map_source (hp hx)
    have dif : DifferentiableAt ℝ ℓ y :=
      (Ls.contDiffAt ((A.chart p).open_target.mem_nhds yT)).differentiableAt (by simp)
    let l : ℝ→L[ℝ]ℝ := μ • ContinuousLinearMap.id ℝ ℝ
    have l_apply (r : ℝ) : l r=μ*r := by simp [l,smul_eq_mul]
    have ds : fderiv ℝ (fun z=>μ*ℓ z) y=l.comp (fderiv ℝ ℓ y) := by
      have eq := (l.hasFDerivAt.comp y dif.hasFDerivAt).fderiv
      change fderiv ℝ (fun z=>l (ℓ z)) y=_ at eq
      simpa only [l_apply] using eq
    have part : (fun j=>normCutSpatialPartial (fun z=>μ*ℓ z) y j)=μ • (fun j=>normCutSpatialPartial ℓ y j) := by
      funext j
      change (fderiv ℝ (fun z=>μ*ℓ z) y) (endUnitAxis j)=μ*(fderiv ℝ ℓ y) (endUnitAxis j)
      simpa only [ContinuousLinearMap.comp_apply,l_apply] using
        congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis j)) ds
    have grad : actualNativeFrameD (A.metric p) (fun z=>μ*ℓ z) y=μ • actualNativeFrameD (A.metric p) ℓ y := by
      unfold actualNativeFrameD actualNativeFrameCovector
      rw [part,Matrix.mulVec_smul]
    change dot (d x) (actualNativeFrameD (A.metric p) (fun z=>μ*ℓ z) y)=μ*a x
    rw [grad]
    dsimp only [a,dot,Pi.smul_apply,smul_eq_mul]
    ring
  have dbQ : ∀ᶠ x in D.markedEndFilter i,|aQ x/Q x|≤H ∧ dot (d x) (d x)≤Cᵣ^2 := by
    filter_upwards [Qa,db] with x h b
    dsimp only [Q]
    rw [h,mul_div_mul_left _ _ mp.ne']
    exact b
  have fQ : Tendsto (fun x=>Q x*(actualDoubleSwitchedPairing (A:=A) E₀ D.height x -
      actualDoubleSwitchedPairing (A:=A) Z₀ D.height x/2)-aQ x) (D.markedEndFilter i) (𝓝 0) := by
    have lim := flux.const_mul μ
    rw [mul_zero] at lim
    apply lim.congr'
    filter_upwards [Qa] with x h
    dsimp only [Q]
    rw [h]
    ring
  have rim := D.actual_one_growing_seed_has_all_its_true_diagonal_rims_using_the_same_original_Maxwell_radial_error
    F inverse sm sym pos U Uo t E Z tR p i hp iU σ hs mark P S₀ inP Q Qs grow trQ err0 side endBounds H Cᵣ Cᵣ₀ dbQ fQ
  exact ⟨P,S₀,inP,src,trQ,rim⟩

#print axioms ActualSpinEndHeightCover.actual_one_true_ADM_conformal_jet_and_its_original_Maxwell_error_produce_the_mass_calibrated_growing_seed_its_weighted_source_and_every_original_rim
end
end EMClassification.Tod3.SpinEnd
