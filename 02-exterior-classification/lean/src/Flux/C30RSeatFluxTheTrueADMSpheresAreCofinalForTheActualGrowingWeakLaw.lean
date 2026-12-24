import integration_tod3.SpinActualCompactCorrectionsLeaveTheCompleteOriginalDiracAndMaxwellEndFluxUnchangedOnEveryMarkedTail
import integration_tod3.SpinActualUnreflectedGrowingBookCoreSource
import integration_tod3.SpinActualGrowingSequenceSameFoldedSource
import integration_tod3.SpinActualEachFixedOriginalGrowingSeedWithItsTrueGeometricRimProducesAllLocalDiracDataWithoutAssumingAnySpinorSequence
import _native_ldh_flux_15.C30RSeatFluxIntrinsicSphereDensity
import integration_tod3.SpinActualTheSameRawErnstSquareFourGenuineMaxwellRowsAndOneSmallTiltGiveTheFullUnscaledPhysicalTwoSignVectorRemainder

/-! The physical cutoff in C30R tests whole marked ends, not only
selected rays. The genuine full ADM spheres are cofinal in the
same end and give back the marked cutoff filter. In local
coordinates, scalar Maxwell and spin test fluxes use the same
metric-raised height covector. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Metric Matrix Tod4 RestHarmonic
  SpinClifford SpinEnd SpinRegularization SpinCompactness SpinRigidity SpinWeak PairedGeometry SwitchedFlux
open EMClassification.PairedFlux
open scoped Topology Manifold ContDiff Matrix ENNReal BigOperators
noncomputable section
set_option autoImplicit false

variable {M J:Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype J]
  {A:ActualSpatialMetricAtlas M}

/- The marked filter in the exact outgoing region is the physical
one; every original whole sphere goes to it uniformly in angle. -/
theorem actual_growing_rim_full_ADM_spheres_land_uniformly_in_the_same_marked_end
    {Q I:Type*} [TopologicalSpace Q] (D:ActualSpinEndHeightCover M J) (i:J)
    (k:OpenPartialHomeomorph Q SpaceModel) (inc:Q→M) (R:ℝ)
    (cof:∀ y:SpaceModel,R≤‖y‖→y∈k.target ∧ inc (k.symm y)∈D.tail i ∧
      D.depth i (inc (k.symm y))=Real.log ‖y‖)
    {base:Filter I} (r:I→ℝ) (rFar:Tendsto r base atTop) :
    Tendsto (fun j:I×GraphUnitSphere=>inc (k.symm (r j.1 • j.2.val)))
      (base ×ˢ (⊤:Filter GraphUnitSphere)) (D.markedEndFilter i) := by
  apply Filter.tendsto_def.2
  intro B hb
  obtain ⟨u, h⟩ := (D.eventually_on_same_marked_end i _).1 hb
  have r0:Tendsto (fun j:I×GraphUnitSphere=>r j.1) (base ×ˢ (⊤:Filter GraphUnitSphere)) atTop:=
    rFar.comp tendsto_fst
  filter_upwards [r0.eventually_ge_atTop (max R (Real.exp u))] with j hj
  let y:=r j.1 • j.2.val
  have dist1 : dist j.2.val (0:SpaceModel) = 1 := j.2.property
  have norm1 : ‖j.2.val‖=1 := by simpa only [dist_zero_right] using dist1
  have pr:0<r j.1:=(Real.exp_pos u).trans_le ((le_max_right _ _).trans hj)
  have yr:‖y‖=r j.1:=by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pr,norm1,mul_one]
  have hw:max R (Real.exp u)≤‖y‖:=yr.symm ▸ hj
  have hy:=cof y ((le_max_left _ _).trans hw)
  have er:Real.exp u≤‖y‖:=(le_max_right _ _).trans hw
  have far:u≤Real.log ‖y‖:=(Real.le_log_iff_exp_le ((Real.exp_pos u).trans_le er)).2 er
  exact h _ hy.2.1 (hy.2.2.symm ▸ far)

/-- Eventual statements on all sufficiently late actual spherical
rims are equivalent to eventual statements on the genuine end
itself. This uses both proved directions of the actual cofinal
chart, and no compactness claim for an open complement. -/
theorem actual_every_late_point_of_the_same_original_marked_ADM_end_is_on_one_of_its_true_whole_spherical_rims
    (D:ActualSpinEndHeightCover M J) (i:J) (p:M) (R c:ℝ)
    (cof:∀ y:SpaceModel,R≤‖y‖→y∈(A.chart p).target ∧ (A.chart p).symm y∈D.tail i ∧
      D.depth i ((A.chart p).symm y)=Real.log ‖y‖)
    (tail:D.tail i⊆(A.chart p).source)
    (radial:∀x∈D.tail i,c<D.depth i x→‖A.chart p x‖=Real.exp (D.depth i x))
    (Q:M→Prop) :
    (∀ᶠx in D.markedEndFilter i,Q x) ↔
      ∀ᶠz:ℝ×GraphUnitSphere in atTop ×ˢ (⊤:Filter GraphUnitSphere),Q ((A.chart p).symm (z.1 • z.2.val)) := by
  let P:=A.chart p
  let F:=fun (z:ℝ×GraphUnitSphere)=>P.symm (z.1 • z.2.val)
  have w:Tendsto F (atTop ×ˢ (⊤:Filter GraphUnitSphere)) (D.markedEndFilter i) :=
    actual_growing_rim_full_ADM_spheres_land_uniformly_in_the_same_marked_end D i P id R
      (by simpa only [id_eq] using cof) id tendsto_id
  refine ⟨fun u=>w.eventually u,?_⟩
  intro yes
  have all : ∀ᶠr:ℝ in atTop,∀ direction:GraphUnitSphere,Q (P.symm (r • direction.val)) := by
    change {z:ℝ×GraphUnitSphere|Q (F z)} ∈ atTop ×ˢ (⊤:Filter GraphUnitSphere) at yes
    exact Filter.mem_prod_top.1 yes
  obtain ⟨t,tP⟩ := eventually_atTop.1 all
  refine (D.eventually_on_same_marked_end i _).2 ⟨max (c+1) (Real.log (max t 1)),?_⟩
  intro x hx depth
  have bigc : c<D.depth i x := (lt_add_one c).trans_le ((le_max_left _ _).trans depth)
  have root : Real.log (max t 1)≤D.depth i x := (le_max_right _ _).trans depth
  have tpos : 0<max t 1:=zero_lt_one.trans_le (le_max_right _ _)
  have r := radial x hx bigc
  have rp : 0<‖P x‖ := by rw [r]; exact Real.exp_pos _
  have great : t≤‖P x‖ := (le_max_left t 1).trans (by
    rw [r]
    have q := Real.exp_le_exp.mpr root
    rwa [Real.exp_log tpos] at q)
  let direction:GraphUnitSphere:=⟨‖P x‖⁻¹ • P x, mem_sphere.2 (by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),inv_mul_cancel₀ rp.ne'])⟩
  have radiusEq : ‖P x‖ • direction.val=P x := by
    change ‖P x‖ • (‖P x‖⁻¹ • P x)=P x
    rw [smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
  exact (by simpa only [radiusEq,P.left_inv (tail hx)] using tP ‖P x‖ great direction)

/-- This is the cutoff-filter form needed by the unreflected and
the actual original-half folded weak laws. -/
theorem actual_vanishing_of_the_same_current_on_entire_far_ADM_spheres_is_vanishing_in_the_true_marked_end_filter
    (D:ActualSpinEndHeightCover M J) (i:J) (p:M) (R c:ℝ)
    (cof:∀ y:SpaceModel,R≤‖y‖→y∈(A.chart p).target ∧ (A.chart p).symm y∈D.tail i ∧
      D.depth i ((A.chart p).symm y)=Real.log ‖y‖)
    (tail:D.tail i⊆(A.chart p).source)
    (radial:∀x∈D.tail i,c<D.depth i x→‖A.chart p x‖=Real.exp (D.depth i x))
    (B:M→ℝ) :
    Tendsto B (D.markedEndFilter i) (𝓝 0) ↔
      Tendsto (fun z:ℝ×GraphUnitSphere=>B ((A.chart p).symm (z.1 • z.2.val)))
        (atTop ×ˢ (⊤:Filter GraphUnitSphere)) (𝓝 0) := by
  simp only [Filter.tendsto_def]
  constructor
  · intro a u hu
    exact (actual_every_late_point_of_the_same_original_marked_ADM_end_is_on_one_of_its_true_whole_spherical_rims
      D i p R c cof tail radial (fun x=>B x∈u)).1 (a u hu)
  · intro a u hu
    exact (actual_every_late_point_of_the_same_original_marked_ADM_end_is_on_one_of_its_true_whole_spherical_rims
      D i p R c cof tail radial (fun x=>B x∈u)).2 (a u hu)

omit [ChartedSpace SpaceModel M] [Fintype J] in
theorem actual_the_genuine_original_divergence_field_pairs_the_cutoff_through_its_true_native_covector_and_orthonormal_frame
    (J:RestActualSpatialDivergenceField A) (s:M→ℝ) (ss:restActualSpatialWrittenSmooth A s)
    (p x:M) (px:x∈(A.chart p).source)
    (sy:∀a b,A.metric p (A.chart p x) a b=A.metric p (A.chart p x) b a)
    (po:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p (A.chart p x)) v) :
    let y:=A.chart p x
    let h:=A.metric p
    J.pairing s x=dot3 (actualNativeFrameD h (s∘(A.chart p).symm) y)
      (actualSpinCoframe (h y) *ᵥ (J.vector p y).ofLp) := by
  intro y h
  let g:=fun a=>normCutSpatialPartial (s∘(A.chart p).symm) y a
  let V:V3:=(J.vector p y).ofLp
  let F:=actualSpinFrame (h y)
  let C:=actualSpinCoframe (h y)
  have read:J.pairing s x=dot3 g V := by
    rw [J.pairing_read_in_any_chart s ss p x px]
    change fderiv ℝ (s∘(A.chart p).symm) y (J.vector p y)=dot3 g V
    nth_rw 1 [←sum_smul_endUnitAxis (J.vector p y)]
    rw [map_sum]
    simp only [map_smul,smul_eq_mul,dot3,g,V,normCutSpatialPartial,Fin.sum_univ_three]
    ring
  have D:F*C=1:=(actual_spin_coframe_dual_exact _ sy po).2
  calc
    _=dot3 g V:=read
    _=dot3 (F.transpose *ᵥ g) (C *ᵥ V):=by
      rw [dot_on_transposed_legs,Matrix.transpose_transpose,Matrix.mulVec_mulVec,D,Matrix.one_mulVec]
    _=_:=rfl

/- A single true original vector remainder for each sign suffices
for its actual height-cutoff remainder, with the exact unscaled
constant multiplying only the test amplitude. -/
omit [ChartedSpace SpaceModel M] [Fintype J] in
theorem actual_the_two_original_Maxwell_vector_remainders_give_the_weak_height_prices_for_the_same_original_fields
    (p:M) (E Z:RestActualSpatialDivergenceField A) (s:M→ℝ) (ss:restActualSpatialWrittenSmooth A s)
    (L:SpaceModel→ℝ) (μ:ℝ) {f:Filter M}
    (r:∀ᶠx in f,x∈(A.chart p).source ∧
      (∀a b,A.metric p (A.chart p x) a b=A.metric p (A.chart p x) b a) ∧
      (∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p (A.chart p x)) v))
    (B:ℝ) (Bn:0≤B) :
    let y:=A.chart p
    let h:=A.metric p
    let d:=fun x=>actualNativeFrameD h (s∘y.symm) (y x)
    let grad:=fun x=>actualNativeFrameD h L (y x)
    let E₀:=fun x=>actualSpinCoframe (h (y x)) *ᵥ (E.vector p (y x)).ofLp
    let Z₀:=fun x=>actualSpinCoframe (h (y x)) *ᵥ (Z.vector p (y x)).ofLp
    (∀ᶠx in f,sq3 (d x)≤B^2) →
    (∀σ:ℝ,|σ|≤1→Tendsto (fun x=>L (y x) • (E₀ x-(σ/2) • Z₀ x)-grad x) f (𝓝 0)) →
    ∀σ:ℝ,|σ|≤1→Tendsto (fun x=>μ*L (y x)*(E.pairing s x-(σ/2)*Z.pairing s x)-
      μ*dot3 (d x) (grad x)) f (𝓝 0) := by
  intro y h d grad E₀ Z₀ bound src σ σ₁
  let e:=fun x=>L (y x) • (E₀ x-(σ/2) • Z₀ x)-grad x
  have eq : ∀ᶠx in f,μ*L (y x)*(E.pairing s x-(σ/2)*Z.pairing s x)-μ*dot3 (d x) (grad x)=
      μ*dot3 (d x) (e x) := by
    filter_upwards [r] with x h₀
    rw [actual_the_genuine_original_divergence_field_pairs_the_cutoff_through_its_true_native_covector_and_orthonormal_frame E s ss p x h₀.1 h₀.2.1 h₀.2.2,
      actual_the_genuine_original_divergence_field_pairs_the_cutoff_through_its_true_native_covector_and_orthonormal_frame Z s ss p x h₀.1 h₀.2.1 h₀.2.2]
    change μ*L (y x)*(dot3 (d x) (E₀ x)-(σ/2)*dot3 (d x) (Z₀ x))-
      μ*dot3 (d x) (grad x)=_
    simp only [e,dot3,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  have ssq : Tendsto (fun x=>sq3 (e x)) f (𝓝 0) := by
    have C:Continuous (sq3:V3→ℝ) := by
      unfold sq3 dot3
      fun_prop
    change Tendsto (sq3 ∘ e) f (𝓝 0)
    have zero : sq3 (0:V3)=0 := by simp [sq3,dot3]
    rw [←zero]
    exact C.continuousAt.tendsto.comp (src σ σ₁)
  have small : Tendsto (fun x => |μ| * B * Real.sqrt (sq3 (e x))) f (𝓝 0) := by
    simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp ssq).const_mul (|μ| * B)
  have lim:Tendsto (fun x=>μ*dot3 (d x) (e x)) f (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    simp only [Real.norm_eq_abs,abs_mul]
    refine squeeze_zero' (.of_forall fun _=>mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_ small
    filter_upwards [bound] with x b
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg μ)
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg Bn (Real.sqrt_nonneg _))).1
    rw [sq_abs,mul_pow,Real.sq_sqrt (norm_sq3_nonneg _)]
    exact (dotEuclidean_cauchy (d x) (e x)).trans
      (mul_le_mul_of_nonneg_right b (norm_sq3_nonneg _))
  exact lim.congr' (eq.mono (fun _ h => h.symm))

section OnePhysicalOriginalHalf
variable [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M] [IsManifold CutModel ∞ M]

/-- Once the true physical seed's rims have been paid, one single
range approximation chooses all its compact corrections. The
native weak law is then the original Gauss law for THAT actual
sequence and the same unreflected fields. Neither vanishing
corrected rim data nor a second analytical sequence are inputs. -/
theorem actual_one_original_seed_and_its_own_zero_rims_generate_the_same_complete_small_defect_sequence
    (D:ActualSpinEndHeightCover M J) (F:ActualC30RMarkedSpinLift A) (B:ActualSpinBorelPartition A)
    (comp:∀φ:M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (inv:∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (sm:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym:∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos:∀p y,y∈(A.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (tr:∀p q x,x∈(A.chart p).source∩(A.chart q).source→ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (t R:M→ℝ) (E Z:RestActualSpatialDivergenceField A)
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z) (ts:restActualSpatialWrittenSmooth A t) (Rc:Continuous R)
    (c:ℝ) (c₀:0≤c) (cb:∀x,|R x|≤c)
    (mark:∀ x,F.coframe x=ᶠ[𝓝 (A.chart x x)]
      (fun y=>actualPhysicalOrientedSpinCoframe (G.sigma x) (A.metric x y)))
    (V:ℝ) (vol:∀(i:J) (n:ℕ),A.volume {x:M|x∈D.tail i ∧ D.depth i x∈Icc (n:ℝ) ((n:ℝ)+1)}
      ≤ENNReal.ofReal V)
    (dense:(B.actualWeightedDiracRange F sm D.markedWeight D.markedWeight_continuous D.markedWeight_positive).topologicalClosure=⊤)
    (hI:Integrable (D.markedPhysicalRegularizationDensity F) A.volume)
    (ψ₀:∀x,F.PhysicalFiber x) (S₀:F.SmoothSection ψ₀)
    (seed:MemLp (B.readHilbert F (F.physicalDirac ψ₀)) 2
      (SpinWeightedMeasure A.volume (fun x=>(D.markedWeight x)⁻¹)))
    (rim:∀n i,Tendsto (actualOneOriginalGrowingEndRim F (actualOriginalGrowingTau D n) t E Z
      (actual_spin_the_original_growing_weight_is_smooth_in_the_same_physical_metric_coordinates D inv n)
      (actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive D n)
      ts sm sym tr ψ₀ S₀ D.height) (D.markedEndFilter i) (𝓝 0)):
    let τ:=actualOriginalGrowingTau D
    let τS:=actual_spin_the_original_growing_weight_is_smooth_in_the_same_physical_metric_coordinates D inv
    let τ₀:=actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive D
    ∃ η:ℕ→(∀x,F.PhysicalFiber x),
      let ψ:=fun n=>F.sectionAdd ψ₀ (η n)
      ∃ Ψ:∀n,F.SmoothSection (ψ n),
      let v:=fun n=>F.markedPhysicalSpinRegularizer (τ n) (ψ n)
      let src:=fun n=>F.markedSameSpinBookSource (τ n) R (ψ n)
      let J:=fun n=>F.markedSpinEnergyDivergenceField (τ n) (ψ n) (τS n) (τ₀ n) (Ψ n) sm sym
      let K:=actualZeroSpatialDivergenceField A
      let W:=fun n=>actualPairedWrittenPhysicalSwitch (v n) (fun _=>0) t
        (F.actual_marked_positive_regularizer_written_smooth (τ n) (ψ n) (τS n) (τ₀ n) (Ψ n)).1
        (fun _=>contDiffOn_const) ts E Z sym tr
      let P:=fun n=>actualPhysicalPairedBulk (W n) (J n) K (src n)
      let e:=fun n=>actualPhysicalTransportSquare (v n) E Z
      (∀n,F.SmoothSection (η n) ∧ IsCompact (F.sectionSupport (η n))) ∧
      (∀n i,∀ᶠx in D.markedEndFilter i,ψ n x=ψ₀ x ∧
        F.physicalDirac (ψ n) x=F.physicalDirac ψ₀ x) ∧
      (∀n i,Tendsto (actualPhysicalPairedCutoffBoundary (W n) (J n) K D.height)
        (D.markedEndFilter i) (𝓝 0)) ∧
      (∀n,Measurable (P n) ∧ Integrable (P n) A.volume) ∧
      (∀n x,0≤e n x ∧ e n x≤P n x ∧
        (v n x)^2*defectQuadratic (G.S x)≤defectWeight (G.S x) 1*P n x) ∧
      (∀n,(∫ x,P n x ∂A.volume)≤∫ x,|src n x| ∂A.volume) ∧
      Tendsto (fun n=>∫x,P n x ∂A.volume) atTop (𝓝 0) := by
  intro τ τS τ₀
  obtain ⟨η, hη, Ψ, same, srcI, _, small⟩ :=
    D.actual_growing_corrected_sequence_pays_its_own_folded_book_source F B inv sm dense ψ₀ S₀ seed R Rc c c₀ cb hI
  let ψ:=fun n=>F.sectionAdd ψ₀ (η n)
  have τC : ∀n,Continuous (τ n) := fun n=>
    continuous_const.mul (NNReal.continuous_coe.comp D.markedWeight_continuous)
  have ends : ∀ n i,Tendsto (actualOneOriginalGrowingEndRim F (τ n) t E Z
      (τS n) (τ₀ n) ts sm sym tr (ψ n) (Ψ n) D.height) (D.markedEndFilter i) (𝓝 0) := by
    intro n i
    apply (rim n i).congr'
    exact (actual_spin_a_compact_correction_agrees_with_all_true_unchanged_seed_rims_near_every_original_end
      D F (τ n) t E Z (τS n) (τ₀ n) ts sm sym tr ψ₀ (η n) S₀ (hη n).1 (Ψ n) (hη n).2 i).symm
  refine ⟨η,Ψ,hη,same,ends,?_⟩
  exact D.actual_unreflected_growing_one_source_produces_true_book_budget F comp t R Rc E Z G ts sym pos tr sm mark
    V vol τ τS τC τ₀ ψ Ψ srcI small ends

#print axioms actual_one_original_seed_and_its_own_zero_rims_generate_the_same_complete_small_defect_sequence
end OnePhysicalOriginalHalf

#print axioms actual_growing_rim_full_ADM_spheres_land_uniformly_in_the_same_marked_end
#print axioms actual_every_late_point_of_the_same_original_marked_ADM_end_is_on_one_of_its_true_whole_spherical_rims
#print axioms actual_vanishing_of_the_same_current_on_entire_far_ADM_spheres_is_vanishing_in_the_true_marked_end_filter
#print axioms actual_the_genuine_original_divergence_field_pairs_the_cutoff_through_its_true_native_covector_and_orthonormal_frame
#print axioms actual_the_two_original_Maxwell_vector_remainders_give_the_weak_height_prices_for_the_same_original_fields
end
end EMClassification.Tod3.C30RSeatFlux
