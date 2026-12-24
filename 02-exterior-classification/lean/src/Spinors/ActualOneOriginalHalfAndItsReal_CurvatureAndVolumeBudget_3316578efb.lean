import integration_tod3.SpinActualTheTrueMetricReflectionPaysCopyEndVolumeAndCurvatureDirectlyFromTheirLabelledOriginalEnds
import integration_tod3.SpinActualTheContinuousNativeScalarCurvatureIsGloballyBoundedFromOnlyTheTrueFiniteEndPricesAndCompactCore
import integration_tod3.SpinActualReflectionGradientSquare
import integration_tod3.SpinActualMarkedCanonicalSourceBridge
import integration_tod3.SpinActualMarkedRegularizationWeight

/-!
The end budgets used by weighted Dirac estimates are all measured
on the same true geometry. The original open half gives the real
slab volume, scalar curvature and height-gradient prices. The
geometric double requires no additional copied-end derivative or
curvature data: the metric isometry carries them as honest scalars.
The remaining compact set pays the uniform height-gradient bound.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 SpatialChartCovariance RestHarmonic
  SpinClifford PairedGeometry
open scoped Topology ContDiff Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M] {A : ActualSpatialMetricAtlas M}

private theorem same_marked_height_squared_as_the_true_canonical_gradient
    (F : ActualC30RMarkedSpinLift A) (u : M→ℝ) (x : M) (ε : ℝ) (hε : ε=1∨ε= -1)
    (sy : ∀ y∈(A.chart x).target,∀j k,A.metric x y j k=A.metric x y k j)
    (po : ∀ y∈(A.chart x).target,∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric x y) v)
    (mark : F.coframe x=ᶠ[𝓝 (A.chart x x)](fun y=>actualPhysicalOrientedSpinCoframe ε (A.metric x y))) :
    let D := actualNativeFrameD (A.metric x) (u ∘ (A.chart x).symm) (A.chart x x)
    (F.physicalScalarGradientLength u x)^2=sq3 D := by
  intro D
  have ε₂ : ε*ε=1 := by rcases hε with h|h <;> norm_num [h]
  have Y := (A.chart x).map_source (A.memSource x)
  have E := (F.actual_marked_frameGamma_of_constant_orientation x Y ε ε₂ sy po mark).1
  have H := F.actual_marked_nativeScalarGradient_is_oriented_canonical x (A.chart x x)
    (u ∘ (A.chart x).symm) ε E
  change F.actualOwnScalarGradient u x=(actualSpinFrameOrientation ε).mulVec D at H
  unfold ActualC30RMarkedSpinLift.physicalScalarGradientLength
  rw [Real.sq_sqrt (ActualC30RMarkedSpinLift.actual_gradient_dot_nonnegative _),H,
    actual_orientation_diagonal_preserves_gradient_dot ε ε₂]
  rfl

theorem actual_the_true_original_scalar_height_gradient_length_is_preserved_by_the_same_geometric_reflection_in_both_native_hands
    (F : ActualC30RMarkedSpinLift A) (u : M→ℝ) (us : restActualSpatialWrittenSmooth A u)
    (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ) (even : ∀x,u (ρ x)=u x)
    (sym : ∀p y,y∈(A.chart p).target→∀i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (mark : M→ℝ) (sgn : ∀x,mark x=1 ∨ mark x= -1)
    (marked : ∀p y,y∈(A.chart p).target→F.coframe p y=actualPhysicalOrientedSpinCoframe (mark p) (A.metric p y)) :
    ∀ x,F.physicalScalarGradientLength u (ρ x)=F.physicalScalarGradientLength u x := by
  intro x
  let q := ρ x
  let e := A.chart x
  let c := A.chart q
  let y := e x
  let z := c q
  let T := c ∘ ρ ∘ e.symm
  let f := u ∘ e.symm
  let g := u ∘ c.symm
  have xp : x∈e.source := A.memSource x
  have xq : q∈c.source := A.memSource q
  have yt : y∈e.target := e.map_source xp
  have zt : z∈c.target := c.map_source xq
  have val : T y=z := by
    change c (ρ (e.symm (e x)))=_
    rw [e.left_inv xp]
  have ov : y∈A.isometryWrittenOverlap ρ x q := by
    refine ⟨yt,?_⟩
    change ρ (e.symm (e x))∈c.source
    rwa [e.left_inv xp]
  have gg : f=ᶠ[𝓝 y]g ∘ T := by
    filter_upwards [(A.isometryWrittenOverlap_open ρ x q).eventually_mem ov] with b hb
    change u (e.symm b)=u (c.symm (c (ρ (e.symm b))))
    have h : ρ (e.symm b)∈c.source := hb.2
    rw [c.left_inv h,even]
  have gn : DifferentiableAt ℝ g z :=
    ((us q).contDiffAt (c.open_target.mem_nhds zt)).differentiableAt (by simp)
  have sq := actual_native_gradient_square_same_under_physical_isometry
    (A.metric x) (A.metric q) T g y (H.actual_written_regular x q x xp xq)
    (val.symm ▸ gn) (sym x y yt) (by rw [val];exact sym q z zt)
    (pos x y yt) (by rw [val];exact pos q z zt) (H.chartMetric x q x xp xq)
  have same : actualNativeFrameD (A.metric x) f y=actualNativeFrameD (A.metric x) (g ∘ T) y := by
    unfold actualNativeFrameD actualNativeFrameCovector normCutSpatialPartial
    rw [gg.fderiv_eq]
  rw [←same,val] at sq
  have markC (a : M) :
      F.coframe a=ᶠ[𝓝 (A.chart a a)](fun b=>actualPhysicalOrientedSpinCoframe (mark a) (A.metric a b)) :=
    ((A.chart a).open_target.eventually_mem ((A.chart a).map_source (A.memSource a))).mono (fun b h=>marked a b h)
  have hx := same_marked_height_squared_as_the_true_canonical_gradient F u x
    (mark x) (sgn x) (sym x) (pos x) (markC x)
  have hq := same_marked_height_squared_as_the_true_canonical_gradient F u q
    (mark q) (sgn q) (sym q) (pos q) (markC q)
  change (F.physicalScalarGradientLength u x)^2=sq3 (actualNativeFrameD (A.metric x) f y) at hx
  change (F.physicalScalarGradientLength u q)^2=sq3 (actualNativeFrameD (A.metric q) g z) at hq
  have pq : 0≤F.physicalScalarGradientLength u q := Real.sqrt_nonneg _
  have px : 0≤F.physicalScalarGradientLength u x := Real.sqrt_nonneg _
  have squared := hx.trans (sq.trans hq.symm)
  calc
    F.physicalScalarGradientLength u q = Real.sqrt ((F.physicalScalarGradientLength u q)^2) := (Real.sqrt_sq pq).symm
    _ = Real.sqrt ((F.physicalScalarGradientLength u x)^2) := congrArg Real.sqrt squared.symm
    _ = F.physicalScalarGradientLength u x := Real.sqrt_sq px

theorem ActualSpinEndHeightCover.actual_one_original_open_half_and_its_geometric_reflection_give_its_intrinsic_height_gradient_and_all_doubled_end_volume_and_curvature_prices
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (inverse : ∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (smooth : ∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀p y,y∈(A.chart p).target→∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (ρ : M≃ₜ M) (H : ActualNativeSpatialIsometry A ρ) (height : ∀x,D.height (ρ x)=D.height x)
    (U : Set M) (Uo : IsOpen U)
    (mark : M→ℝ) (sgn : ∀x,mark x=1 ∨ mark x= -1)
    (marked : ∀p y,y∈(A.chart p).target→F.coframe p y=actualPhysicalOrientedSpinCoframe (mark p) (A.metric p y))
    (V : ℝ) (V₀ : 0≤V)
    (vol : ∀(i : I) (n : ℕ),2≤n→
      A.volume {x : M | x∈U ∧ x∈D.tail i ∧ D.height x∈Icc (n:ℝ) ((n:ℝ)+1)}≤ENNReal.ofReal V)
    (curv : ∀i,∃ T C : ℝ,∀x∈U∩D.tail i,T≤D.height x→
      |actualNativeFullScalarCurvature (A.metric x) (A.chart x x)|≤C)
    (grad : ∀i,∃ T B : ℝ,∀x∈U∩D.tail i,T≤D.height x→
      F.physicalScalarGradientLength D.height x≤B)
    (carry : ∀i,∃(k : Bool) (j : I) (T : ℝ),∀x∈D.tail i,T≤D.depth i x→
      (if k then ρ else Homeomorph.refl M) x∈U∩D.tail j) :
    ∃ (b W R : ℝ),0≤b ∧ 0≤W ∧ 0≤R ∧
      (∀i x,x∈D.tail i→2<D.depth i x→∃p,∃_ : x∈(A.chart p).source,
        let d := F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x)
        dot d d≤b^2) ∧
      (∀(i : I) (n : ℕ),A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (n:ℝ) ((n:ℝ)+1)}
        ≤ENNReal.ofReal W) ∧
      ∀x,|actualSpatialAtlasScalarCurvature A x|≤R := by
  classical
  let s := F.physicalScalarGradientLength D.height
  have ds := actual_smooth_physical_scalar_reads_native inverse D.height_smooth
  have sc : Continuous s := F.actualPhysicalScalarGradientLength_continuous D.height ds
  have invariant : ∀x,s (ρ x)=s x :=
    actual_the_true_original_scalar_height_gradient_length_is_preserved_by_the_same_geometric_reflection_in_both_native_hands
      F D.height ds ρ H height (fun p y hy i j=>congrFun (congrFun (sym p y hy) j) i)
      pos mark sgn marked
  have deep : ∀ i,∃ T C : ℝ,∀x∈D.tail i,T≤D.depth i x→|s x|≤C := by
    intro i
    obtain ⟨k,j,T,h⟩ := carry i
    obtain ⟨T',B,bound⟩ := grad j
    let L := max 2 (max T T')
    refine ⟨L,B,?_⟩
    intro x hx far
    let ϕ := if k then ρ else Homeomorph.refl M
    have own : ϕ x∈U∩D.tail j := h x hx ((le_max_left T T').trans ((le_max_right 2 (max T T')).trans far))
    have D₂ : 2≤D.depth i x := (le_max_left _ _).trans far
    have DH : D.height x=D.depth i x :=
      (D.height_on_end i hx).trans (actual_spin_depth_profile_far _ D₂)
    have EH : D.height (ϕ x)=D.height x := by
      cases k with
      | false => rfl
      | true => exact height x
    have lim : T'≤D.height (ϕ x) := by
      rw [EH,DH]
      exact (le_max_right T T').trans ((le_max_right 2 (max T T')).trans far)
    have eq : s (ϕ x)=s x := by
      cases k with
      | false => rfl
      | true => exact invariant x
    have sx : 0 ≤ s x := Real.sqrt_nonneg _
    rw [abs_of_nonneg sx,←eq]
    exact bound (ϕ x) own lim
  obtain ⟨b,bp,gs⟩ := D.actual_continuous_scalar_has_one_global_bound_from_its_real_finite_ends_and_compact_core s sc deep
  have full := D.actual_the_original_slabs_and_curvature_pay_all_labelled_copy_ends_under_the_one_genuine_metric_reflection
    ρ H U Uo height sym pos smooth V V₀ vol curv carry
  obtain ⟨W,W₀,v⟩ := full.1
  obtain ⟨R,R₀,r⟩ := full.2
  refine ⟨b,W,R,bp,W₀,R₀,?_,v,r⟩
  intro i x hx d₂
  let p := A.chart x
  let y := p x
  have source : x∈p.source := A.memSource x
  have yt : y∈p.target := p.map_source source
  let K := D.tail i∩D.depth i ⁻¹' Ioi (2:ℝ)
  have Ko : IsOpen K :=
    (D.depthSmooth i).continuousOn.isOpen_inter_preimage (D.tailOpen i) isOpen_Ioi
  have germ : (D.height ∘ p.symm)=ᶠ[𝓝 y](D.depth i ∘ p.symm) := by
    have t : Tendsto p.symm (𝓝 y) (𝓝 x) := by
      have P := (p.continuousAt_symm yt).tendsto
      rw [p.left_inv source] at P
      exact P
    filter_upwards [t.eventually (Ko.eventually_mem (show x∈K from ⟨hx,d₂⟩))] with z hz
    exact (D.height_on_end i hz.1).trans (actual_spin_depth_profile_far _ hz.2.le)
  have eq : F.nativeScalarGradient x (D.height ∘ p.symm) y=
      F.nativeScalarGradient x (D.depth i ∘ p.symm) y := by
    unfold ActualC30RMarkedSpinLift.nativeScalarGradient
    rw [germ.fderiv_eq]
  have h : s x≤b := (le_abs_self _).trans (gs x)
  refine ⟨x,source,?_⟩
  change dot (F.nativeScalarGradient x (D.depth i ∘ p.symm) y)
      (F.nativeScalarGradient x (D.depth i ∘ p.symm) y)≤b^2
  rw [←eq]
  have sq : (s x)^2=dot (F.nativeScalarGradient x (D.height ∘ p.symm) y)
      (F.nativeScalarGradient x (D.height ∘ p.symm) y) := Real.sq_sqrt (ActualC30RMarkedSpinLift.actual_gradient_dot_nonnegative _)
  rw [←sq]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

#print axioms actual_the_true_original_scalar_height_gradient_length_is_preserved_by_the_same_geometric_reflection_in_both_native_hands
#print axioms ActualSpinEndHeightCover.actual_one_original_open_half_and_its_geometric_reflection_give_its_intrinsic_height_gradient_and_all_doubled_end_volume_and_curvature_prices
end
end EMClassification.Tod3.SpinEnd
