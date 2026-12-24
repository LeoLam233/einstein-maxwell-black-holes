import integration_tod3.SpinActualTheOriginalGeometricInfinityConstructsOneMarkedSeedItsNativeCofinalSequenceAndEveryRealUnreflectedDiracCoreWithoutAnySpinorOrRimHypothesis
import integration_tod3.SpinActualTheSameRawErnstSquareFourGenuineMaxwellRowsAndOneSmallTiltGiveTheFullUnscaledPhysicalTwoSignVectorRemainder
import integration_tod3.SpinActualOuterGraphShiftFrame
import integration_tod3.SpinActualPairedNativePhysicalSubtraction

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000

theorem actual_spin_any_bounded_true_normal_covector_contracts_a_vanishing_unscaled_native_vector_to_zero
    {X:Type*} {f:Filter X} (d v:X→V3) (B:ℝ) (bd:0≤B)
    (bound:∀ᶠx in f,sq3 (d x)≤B^2) (van:Tendsto v f (𝓝 0)):
    Tendsto (fun x=>dot3 (d x) (v x)) f (𝓝 0):=by
  have term (i:Ix3):Tendsto (fun x=>d x i*v x i) f (𝓝 0):=by
    have a:Tendsto (fun x=>|v x i|) f (𝓝 0):=by
      have h:Tendsto (fun x=>v x i) f (𝓝 0):=(tendsto_pi_nhds.mp van) i
      simpa only [abs_zero] using h.abs
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [mul_zero] using a.const_mul B) (Eventually.of_forall (fun _=>abs_nonneg _))
    filter_upwards [bound] with x bu
    have dd:|d x i|≤B:=(sq_le_sq₀ (abs_nonneg _) bd).mp (by rw [sq_abs];exact (actual_outer_sq3_component_le _ _).trans bu)
    rw [abs_mul];exact mul_le_mul_of_nonneg_right dd (abs_nonneg _)
  simpa only [dot3,zero_add,add_zero] using ((term 0).add (term 1)).add (term 2)

variable {M I:Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I] {A:ActualSpatialMetricAtlas M}

omit [ChartedSpace SpaceModel M] in
theorem actual_spin_the_intrinsic_original_flux_pairing_is_exactly_the_native_unscaled_vector_error_tested_against_its_own_height
    (E Z:RestActualSpatialDivergenceField A) (φ Λ:M→ℝ) (fs:restActualSpatialWrittenSmooth A φ)
    (p x:M) (hx:x∈(A.chart p).source) (sy:∀i j,A.metric p (A.chart p x) i j=A.metric p (A.chart p x) j i)
    (pos:∀v:V3,v≠0→0<spinPhysicalQuadratic (A.metric p (A.chart p x)) v):
    let d:=actualNativeFrameD (A.metric p) (φ ∘ (A.chart p).symm) (A.chart p x)
    let a:=actualNativeFrameD (A.metric p) (Λ ∘ (A.chart p).symm) (A.chart p x)
    Λ x*(E.pairing φ x-Z.pairing φ x/2)-dot d a=
      dot3 d (Λ x • actualPhysicalTransportNativeEPlus E Z p (A.chart p x)-a):=by
  intro d a
  let y:=A.chart p x
  have read:dot3 d (actualPhysicalTransportNativeEPlus E Z p y)=E.pairing φ x-Z.pairing φ x/2:=by
    rw [E.pairing_read_in_any_chart φ fs p x hx,Z.pairing_read_in_any_chart φ fs p x hx]
    rw [actualPhysicalTransportNativeEPlus,actual_spin_native_directional_derivative_transfers (A.metric p) (φ ∘ (A.chart p).symm) y (actualPhysicalTransportEPlusVector E Z p y) sy pos,actualPhysicalTransportEPlusVector,map_sub,map_smul]
    change _-(1/2:ℝ)*_=_
    ring
  change Λ x*(E.pairing φ x-Z.pairing φ x/2)-dot3 d a=dot3 d (Λ x • actualPhysicalTransportNativeEPlus E Z p y-a)
  rw [←read]
  simp only [dot3,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem actual_spin_the_original_marked_end_height_bound_and_actual_unscaled_Ernst_Maxwell_vector_limit_supply_all_native_rim_hypotheses
    (D:ActualSpinEndHeightCover M I) (F:ActualC30RMarkedSpinLift A) (E Z:RestActualSpatialDivergenceField A)
    (i:I) (p:M) (T:D.tail i⊆(A.chart p).source) (Λ:M→ℝ) (far:Tendsto Λ (D.markedEndFilter i) atTop)
    (inverse:∀q,ContMDiffOn CutModel CutModel ∞ (A.chart q).symm (A.chart q).target)
    (B:ℝ) (native:∀j x,x∈D.tail j→2<D.depth j x→∃q,∃_:x∈(A.chart q).source,
      let v:=F.nativeScalarGradient q (D.depth j ∘ (A.chart q).symm) (A.chart q x); dot v v≤B^2)
    (σ:ℝ) (sign:σ=1 ∨ σ= -1)
    (sy:∀y∈(A.chart p).target,∀j k,A.metric p y j k=A.metric p y k j)
    (po:∀y∈(A.chart p).target,∀w:V3,w≠0→0<spinPhysicalQuadratic (A.metric p y) w)
    (mark:∀y∈(A.chart p).target,F.coframe p=ᶠ[𝓝 y] fun z=>actualPhysicalOrientedSpinCoframe σ (A.metric p z))
    (endBound:∃s c:ℝ,0≤c ∧ ∀x∈D.tail i,s≤D.depth i x→|E.pairing D.height x|≤c ∧ |Z.pairing D.height x|≤c):
    let d:=fun x=>actualNativeFrameD (A.metric p) (D.height ∘ (A.chart p).symm) (A.chart p x)
    let l:=fun x=>actualNativeFrameD (A.metric p) (Λ ∘ (A.chart p).symm) (A.chart p x)
    let a:=fun x=>dot (d x) (l x)
    Tendsto (fun x=>Λ x • actualPhysicalTransportNativeEPlus E Z p (A.chart p x)-l x) (D.markedEndFilter i) (𝓝 0) →
    (∃c:ℝ,∀ᶠx in D.markedEndFilter i,|a x/Λ x|≤c ∧ dot (d x) (d x)≤|B|^2) ∧
    Tendsto (fun x=>Λ x*(E.pairing D.height x-Z.pairing D.height x/2)-a x) (D.markedEndFilter i) (𝓝 0):=by
  intro d l a vector
  let v:=fun x=>Λ x • actualPhysicalTransportNativeEPlus E Z p (A.chart p x)-l x
  have onE:∀ᶠx in D.markedEndFilter i,x∈D.tail i:=(D.eventually_on_same_marked_end i _).2 ⟨0,fun _ h _=>h⟩
  have high:∀ᶠx in D.markedEndFilter i,2<D.height x:=(actual_spin_the_true_total_height_escapes_on_each_individual_original_end D i).eventually_gt_atTop _
  have ds:=actual_smooth_physical_scalar_reads_native inverse D.height_smooth
  have dd:∀ᶠx in D.markedEndFilter i,sq3 (d x)≤|B|^2:=by
    filter_upwards [onE,high] with x hx hh
    have yt:=(A.chart p).map_source (T hx)
    have m:=actual_marked_written_gradient_square_on_same_chart F D.height ds p x (T hx) σ sign sy po (mark _ yt)
    rw [sq_abs]
    exact m.symm.trans_le (D.actual_height_gradient_read_on_same_far_end F inverse B native x hh)
  have read:∀ᶠx in D.markedEndFilter i,Λ x*(E.pairing D.height x-Z.pairing D.height x/2)-a x=dot3 (d x) (v x):=onE.mono (fun x hx=>let yt:=(A.chart p).map_source (T hx);actual_spin_the_intrinsic_original_flux_pairing_is_exactly_the_native_unscaled_vector_error_tested_against_its_own_height E Z D.height Λ ds p x (T hx) (sy _ yt) (po _ yt))
  have rem:=(actual_spin_any_bounded_true_normal_covector_contracts_a_vanishing_unscaled_native_vector_to_zero d v |B| (abs_nonneg _) dd vector).congr' (read.mono (fun _ hx=>hx.symm))
  obtain ⟨s,c,cz,bound⟩:=endBound
  refine ⟨⟨2*c+1,?_⟩,rem⟩
  have es:∀ᶠx in D.markedEndFilter i,|E.pairing D.height x|≤c ∧ |Z.pairing D.height x|≤c:=(D.eventually_on_same_marked_end i _).2 ⟨s,bound⟩
  have vr:∀ᶠx in D.markedEndFilter i,|Λ x*(E.pairing D.height x-Z.pairing D.height x/2)-a x|≤1:=by
    have w:=rem.abs.eventually_le_const (by norm_num : |(0:ℝ)|<1)
    exact w
  filter_upwards [es,vr,far.eventually_ge_atTop (1:ℝ),dd] with x h er late dsq
  refine ⟨?_,dsq⟩
  have lp:0<Λ x:=zero_lt_one.trans_le late
  let e:=E.pairing D.height x-Z.pairing D.height x/2
  have eb:|e|≤2*c:=by
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [h.1,h.2,cz]
  have eq:a x/Λ x=e-(Λ x*e-a x)/Λ x:=by field_simp;ring
  rw [eq]
  have rv:|(Λ x*e-a x)/Λ x|≤1:=by
    rw [abs_div,abs_of_pos lp,div_le_one₀ lp];exact er.trans late
  exact (abs_sub _ _).trans (add_le_add eb rv)

#print axioms actual_spin_the_original_marked_end_height_bound_and_actual_unscaled_Ernst_Maxwell_vector_limit_supply_all_native_rim_hypotheses
end
end EMClassification.Tod3.SpinEnd