import integration_tod3.SpinActualTheOnePhysicalCompactInwardBandPaysAllNormalTraceInputsForBothOrders
import integration_tod3.SpinActualUnreflectedGrowingRim
import integration_tod3.SpinActualOneGenuineGrowingTraceAndTheOriginalPhysicalRadialMaxwellRemainderCloseAllItsTrueEndRims
import integration_tod3.SpinActualOneOriginalGrowingSeedRimTransfersToEveryTrueCompactDiracCorrectionOnTheDoubleR2

/-!
The growing seed lives in the true original half of the doubled spin
geometry, not in a Maxwell extension. The exact native spin-energy
pairing is unchanged. On the selected ADM end the only Maxwell input is
the original signed radial cancellation. On any other original end the
same seed is zero on a whole end germ.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak
  SwitchedFlux SpinRegularization SpinRigidity
open scoped Topology ContDiff Matrix Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M] {A : ActualSpatialMetricAtlas M}

private theorem original_diagonal_rim_read
    (F : ActualC30RMarkedSpinLift A) (τ t s Λ : M→ℝ) (E Z : M→SpaceModel)
    (ψ : ∀x,F.PhysicalFiber x) (Ψ : F.SmoothSection ψ)
    (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀x,0<τ x)
    (ss : restActualSpatialWrittenSmooth A s)
    (sym : ∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀p y,y∈(A.chart p).target→∀w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (sm : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (p x : M) (px : x∈(A.chart p).source) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (mark : F.coframe p=ᶠ[𝓝 (A.chart p x)](fun w=>actualPhysicalOrientedSpinCoframe σ (A.metric p w)))
    (germ : (fun w=>F.squaredNorm (ψ ((A.chart p).symm w)))=ᶠ[𝓝 (A.chart p x)]
      (fun w=>(Λ ((A.chart p).symm w))^2))
    (Ld : DifferentiableAt ℝ (Λ ∘ (A.chart p).symm) (A.chart p x)) :
    let y := A.chart p x
    let z := markedSpinWrittenUnoriented F ψ p σ
    let d := actualNativeFrameD (A.metric p) (s ∘ (A.chart p).symm) y
    let dΛ := dot d (actualNativeFrameD (A.metric p) (Λ ∘ (A.chart p).symm) y)
    sqSpin (z y)=(Λ x)^2 ∧
      (F.markedPhysicalSpinRegularizer τ ψ x)^2=(f ((Λ x)^2) (τ x))^2 ∧
      actualOneNativeDiagonalGrowingRim F τ t s E Z τS τ₀ sm sym ψ Ψ x =
        pairedNormalFlux ((F.markedPhysicalSpinRegularizer τ ψ x)^2) 0 (t x)
          (actualDoubleSwitchedPairing (A:=A) E s x) (actualDoubleSwitchedPairing (A:=A) Z s x) -
          (1/(f (sqSpin (z y)) (τ x))^2)*
            (2*Λ x*dΛ+2*hRe (clV d (actualNativeCovariantDirac (A.metric p) z y)) (z y)) := by
  intro y z d dΛ
  let c := A.chart p
  let L := Λ ∘ c.symm
  have yT : y∈c.target := c.map_source px
  have xy : c.symm y=x := c.left_inv px
  have gr : (fun w=>sqSpin (z w))=ᶠ[𝓝 y](fun w=>(L w)^2) := by
    filter_upwards [c.open_target.eventually_mem yT,germ] with w hw g
    exact (actual_marked_unoriented_spin_reads_same_growing_square F ψ p w hw σ hσ).trans g
  have S : sqSpin (z y)=(Λ x)^2 := by
    have w := gr.eq_of_nhds
    change sqSpin (z y)=(Λ (c.symm y))^2 at w
    rwa [xy] at w
  have V : F.squaredNorm (ψ x)=(Λ x)^2 := by
    have w := germ.eq_of_nhds
    change F.squaredNorm (ψ (c.symm y))=(Λ (c.symm y))^2 at w
    rwa [xy] at w
  have J := actual_marked_spin_height_current_is_same_physical_pairing F τ s ψ Ψ τS τ₀ ss sm sym pos p x px σ hσ mark
  change (F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ sm sym).pairing s x =
    actualNativeRegSpinA z (τ ∘ c.symm) y *
      (dot d (actualNativeFrameD (A.metric p) (fun w=>sqSpin (z w)) y)+
        2*hRe (clV d (actualNativeCovariantDirac (A.metric p) z y)) (z y)) at J
  rw [actual_native_growing_square_germ_gradient (A.metric p) z L y gr Ld] at J
  have a : actualNativeRegSpinA z (τ ∘ c.symm) y=1/(f (sqSpin (z y)) (τ x))^2 := by
    unfold actualNativeRegSpinA actualNativeRegSpinF
    rw [Function.comp_apply,xy]
  have dL : dot d ((2*L y) • actualNativeFrameD (A.metric p) L y)=2*Λ x*dΛ := by
    rw [show L y=Λ x from congrArg Λ xy]
    simp only [dΛ,L,dot,Pi.smul_apply,smul_eq_mul]
    ring
  rw [a,dL] at J
  refine ⟨S,?_ ,?_⟩
  · unfold ActualC30RMarkedSpinLift.markedPhysicalSpinRegularizer
    rw [V]
  · unfold actualOneNativeDiagonalGrowingRim
    rw [J]

theorem ActualSpinEndHeightCover.actual_one_growing_seed_has_all_its_true_diagonal_rims_using_the_same_original_Maxwell_radial_error
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (inverse : ∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (sm : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀p y,y∈(A.chart p).target→∀w : Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (t : M→ℝ)
    (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo))
    (tR : ∀x∈U,0≤t x ∧ t x≤1)
    (p : M) (i : I) (hp : D.tail i⊆(A.chart p).source) (iU : D.tail i⊆U)
    (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (mark : ∀y∈(A.chart p).target,F.coframe p=ᶠ[𝓝 y](fun w=>actualPhysicalOrientedSpinCoframe σ (A.metric p w)))
    (ψ : ∀x,F.PhysicalFiber x) (Ψ : F.SmoothSection ψ) (supp : F.sectionSupport ψ⊆D.tail i)
    (Λ : M→ℝ) (Ls : ContDiffOn ℝ ∞ (Λ ∘ (A.chart p).symm) (A.chart p).target) (grow : Tendsto Λ (D.markedEndFilter i) atTop)
    (trace : ∀ᶠ x in D.markedEndFilter i,F.squaredNorm (ψ x)=(Λ x)^2)
    (dir : Tendsto (fun x=>Real.sqrt (F.squaredNorm (F.physicalDirac ψ x))) (D.markedEndFilter i) (𝓝 0))
    (side : ∀ᶠ x in D.markedEndFilter i,t x≤4/5)
    (endBounds : ∀j,∃C : ℝ,0≤C ∧ ∀ᶠx in D.markedEndFilter j,∀h : x∈U,
       |E.pairing (D.height ∘ Subtype.val) ⟨x,h⟩|≤C ∧
       |Z.pairing (D.height ∘ Subtype.val) ⟨x,h⟩|≤C)
    (H B : ℝ) (B₀ : 0≤B) :
    let E₀ := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E (fun _=>0)
    let Z₀ := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z (fun _=>0)
    let d := fun x=>actualNativeFrameD (A.metric p) (D.height ∘ (A.chart p).symm) (A.chart p x)
    let a := fun x=>dot (d x) (actualNativeFrameD (A.metric p) (Λ ∘ (A.chart p).symm) (A.chart p x))
    (∀ᶠ x in D.markedEndFilter i,|a x/Λ x|≤H ∧ dot (d x) (d x)≤B^2) →
    Tendsto (fun x=>Λ x*(actualDoubleSwitchedPairing (A:=A) E₀ D.height x -
      actualDoubleSwitchedPairing (A:=A) Z₀ D.height x/2)-a x) (D.markedEndFilter i) (𝓝 0) →
    ∀n j,(∀ᶠ x in D.markedEndFilter j,x∈U) →
      Tendsto (actualOneNativeDiagonalGrowingRim F (actualOriginalGrowingTau D n) t D.height E₀ Z₀
        (actual_spin_the_original_growing_weight_is_smooth_in_the_same_physical_metric_coordinates D inverse n)
        (actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive D n)
        sm sym ψ Ψ) (D.markedEndFilter j) (𝓝 0) := by
  classical
  intro E₀ Z₀ d a bd flux n j hup
  let τ := actualOriginalGrowingTau D n
  let τs := actual_spin_the_original_growing_weight_is_smooth_in_the_same_physical_metric_coordinates D inverse n
  let τp := actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive D n
  let e := actualDoubleSwitchedPairing (A:=A) E₀ D.height
  let z := actualDoubleSwitchedPairing (A:=A) Z₀ D.height
  let v := F.markedPhysicalSpinRegularizer τ ψ
  let J := F.markedSpinEnergyDivergenceField τ ψ τs τp Ψ sm sym
  have zeroτ := actual_spin_the_regularization_of_the_true_end_height_vanishes_at_every_original_infinite_face D j n
  have tj : ∀ᶠ x in D.markedEndFilter j,x∈D.tail j :=
    (D.eventually_on_same_marked_end j _).2 ⟨0,fun _ hx _=>hx⟩
  obtain ⟨C,C₀,CN⟩ := endBounds j
  have bound : ∀ᶠ x in D.markedEndFilter j,|e x|≤C ∧ |z x|≤C := by
    filter_upwards [CN,hup] with x h hx
    let X : U := ⟨x,hx⟩
    have he : e x=E.pairing (D.height ∘ Subtype.val) X :=
      actual_spin_original_diagonal_pairing_is_the_intrinsic_pairing_on_the_true_open_half U Uo D.height E (fun _=>0) X
    have hz : z x=Z.pairing (D.height ∘ Subtype.val) X :=
      actual_spin_original_diagonal_pairing_is_the_intrinsic_pairing_on_the_true_open_half U Uo D.height Z (fun _=>0) X
    rw [he,hz]
    exact h hx
  by_cases eq : j=i
  · subst j
    let w := markedSpinWrittenUnoriented F ψ p σ
    let y := A.chart p
    let W := fun x=>actualNativeCovariantDirac (A.metric p) w (y x)
    have g := actual_spin_a_property_true_deep_on_one_original_marked_end_is_true_on_whole_open_neighborhoods_deep_on_that_same_end D i _ trace
    have read : ∀ᶠ x in D.markedEndFilter i,sqSpin (w (y x))=(Λ x)^2 ∧
        (v x)^2=(f ((Λ x)^2) (τ x))^2 ∧
        actualOneNativeDiagonalGrowingRim F τ t D.height E₀ Z₀ τs τp sm sym ψ Ψ x =
          pairedNormalFlux ((v x)^2) 0 (t x) (e x) (z x) -
          (1/(f (sqSpin (w (y x))) (τ x))^2)*
            (2*Λ x*a x+2*hRe (clV (d x) (W x)) (w (y x))) := by
      filter_upwards [tj,g] with x hx G
      have Y : y x∈(A.chart p).target := (A.chart p).map_source (hp hx)
      have xy : (A.chart p).symm (y x)=x := (A.chart p).left_inv (hp hx)
      have same : Tendsto (A.chart p).symm (𝓝 (y x)) (𝓝 x) := by
        have u := ((A.chart p).continuousAt_symm Y).tendsto
        rw [xy] at u
        exact u
      exact original_diagonal_rim_read F τ t D.height Λ E₀ Z₀ ψ Ψ τs τp
        (actual_smooth_physical_scalar_reads_native inverse D.height_smooth) sym pos sm p x (hp hx)
        σ hσ (mark _ Y) (same.eventually G)
        ((Ls.contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by simp))
    have dirRead : Tendsto (fun x=>Real.sqrt (sqSpin (W x))) (D.markedEndFilter i) (𝓝 0) := by
      apply dir.congr'
      filter_upwards [tj] with x hx
      have Y : y x∈(A.chart p).target := (A.chart p).map_source (hp hx)
      have rows (y : SpaceModel) (hy : y∈(A.chart p).target) (k m : Ix3) :
          A.metric p y k m=A.metric p y m k := congrFun (congrFun (sym p y hy) m) k
      have r := actual_marked_dirac_physical_norm_reads_unoriented_native F ψ Ψ p (y x) Y
        σ hσ rows (pos p) (mark _ Y) sm
      change F.squaredNorm (F.physicalDirac ψ ((A.chart p).symm (y x)))=sqSpin (W x) at r
      rw [(A.chart p).left_inv (hp hx)] at r
      exact congrArg Real.sqrt r
    have ep : ∀ᶠ x in D.markedEndFilter i,|e x-z x/2|≤2*C := bound.mono fun x h=>by
      have b := abs_sub (e x) (z x/2)
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
      linarith only [b,h.1,h.2,C₀]
    have em : ∀ᶠ x in D.markedEndFilter i,|e x+z x/2|≤2*C := bound.mono fun x h=>by
      have b := abs_add_le (e x) (z x/2)
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
      linarith only [b,h.1,h.2,C₀]
    have T := actual_growing_full_height_difference_tends_zero Λ τ
      (fun x=>(v x)^2) (fun _=>0) t e z a (fun x=>w (y x)) W d
      grow zeroτ tendsto_const_nhds side (Eventually.of_forall fun _=>le_rfl)
      (read.mono fun _ h=>⟨h.1,h.2.1⟩) (Eventually.of_forall τp)
      (2*C) (2*C) B H B₀ ep em (bd.mono fun _ h=>h.1) flux (bd.mono fun _ h=>h.2) dirRead
    exact T.congr' (read.mono fun _ h=>h.2.2.symm)
  · have off : ∀ᶠx in D.markedEndFilter j,x∉F.sectionSupport ψ :=
      tj.mono fun x hx h=>Set.disjoint_left.mp (D.sep j i eq) hx (supp h)
    have est : ∀ᶠ x in D.markedEndFilter j,
        |actualOneNativeDiagonalGrowingRim F τ t D.height E₀ Z₀ τs τp sm sym ψ Ψ x|≤(3*C)*τ x := by
      filter_upwards [off,bound,hup] with x xo h xu
      have j0 : J.pairing D.height x=0 := by
        unfold RestActualSpatialDivergenceField.pairing
        change (fderiv ℝ (D.height ∘ (A.chart x).symm) (A.chart x x))
          (F.markedSpinEnergyVector τ ψ x (A.chart x x))=0
        rw [F.actual_markedEnergyVector_zero_off_physical_spin_support τ ψ Ψ (A.memSource x) xo,map_zero]
      have ψ0 : ψ x=F.realZero x := not_ne_iff.mp fun h=>xo (subset_closure h)
      have v2 : (v x)^2=τ x := by
        unfold v ActualC30RMarkedSpinLift.markedPhysicalSpinRegularizer
        rw [ψ0,F.squaredNorm_realZero,source_f_square,zero_add,Real.sqrt_sq (τp x).le]
      change |pairedNormalFlux ((v x)^2) 0 (t x) (e x) (z x)-J.pairing D.height x|≤_
      rw [v2,j0,sub_zero]
      simpa only [add_zero] using actual_scalar_paired_small_tail_current_price _ _ _ _ _ C
        (τp x).le le_rfl (tR x xu).1 (tR x xu).2 h.1 h.2
    have p : Tendsto (fun x=>(3*C)*τ x) (D.markedEndFilter j) (𝓝 0) := by
      simpa only [mul_zero] using zeroτ.const_mul (3*C)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds p
      (Eventually.of_forall fun _=>abs_nonneg _) est

#print axioms ActualSpinEndHeightCover.actual_one_growing_seed_has_all_its_true_diagonal_rims_using_the_same_original_Maxwell_radial_error
end
end EMClassification.Tod3.SpinEnd
