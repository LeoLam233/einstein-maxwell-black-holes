import C30RTod5TheActualOldFillProducesItsOwnMaximalSeedFromTheFixedPhysicalZeroCoreAndSignedEndBandsR6
import C30RTod5CofinalNativeRoomsReadTheExactOriginalHeightsAndTensorsR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

private theorem c30rTod5_the_actual_future_clock_of_a_smooth_graph_increases_on_its_own_native_path_chain
    (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B) (Z : (x : B)→ActualFillingWrittenVector x)
    (s : ℝ) (u : B→ℝ) (us : ContMDiff CutModel RModel 1 u)
    (orientation : ∀ (x : B) (t : ℝ) (v : ActualFillingWrittenVector x),0<t→
      filledADMShiftPair (A x) (h x) (Z x) s (t,v) (t,v)<0→
      0<t-actualStationaryRealTangent (mfderiv CutModel RModel u x v))
    {p q : ℝ×B} (P : Relation.TransGen (actualFillingOriginalSplitPiece A h Z s) p q) :
    p.1-u p.2≤q.1-u q.2 := by
  let D (p : ℝ×B) := p.1-u p.2
  have one {p q : ℝ×B} (P : actualFillingOriginalSplitPiece A h Z s p q) : D p≤D q := by
    obtain ⟨t,x,p₀,q₀,tc,xc,steps⟩ := P
    let f (r : ℝ) := t r-u (x r)
    have fc : ContinuousOn f (Icc (0:ℝ) 1) := tc.sub (us.continuous.comp_continuousOn xc)
    have fd (r : ℝ) (R : r∈Ioo (0:ℝ) 1) : DifferentiableAt ℝ f r∧0≤deriv f r := by
      obtain ⟨td,xd,tp,F⟩ := steps r R
      have ud : MDifferentiableAt CutModel RModel u (x r) :=
        us.contMDiffAt.mdifferentiableAt (by simp)
      have yd : DifferentiableAt ℝ (u∘x) r :=
        mdifferentiableAt_iff_differentiableAt.mp (ud.comp r xd)
      refine ⟨td.sub yd,?_⟩
      have E := congrArg (fun L : TangentSpace RModel r→L[ℝ] TangentSpace RModel (u (x r))=>
        actualStationaryRealTangent (L (show ℝ from 1))) (mfderiv_comp r ud xd)
      rw [mfderiv_eq_fderiv] at E
      have yD : deriv (u∘x) r=
          actualStationaryRealTangent (mfderiv CutModel RModel u (x r)
            (mfderiv RModel CutModel x r (show ℝ from 1))) :=
        yd.hasFDerivAt.hasDerivAt.deriv.symm.trans E
      change 0≤deriv (t-(u∘x)) r
      rw [(td.hasDerivAt.sub yd.hasDerivAt).deriv,yD]
      exact (orientation _ _ _ tp F).le
    have mono : MonotoneOn f (Icc (0:ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) fc
      · intro r R
        rw [interior_Icc] at R
        exact (fd r R).1.differentiableWithinAt
      · intro r R
        rw [interior_Icc] at R
        exact (fd r R).2
    have s := mono (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
      (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩) zero_le_one
    change D (t 0,x 0)≤D (t 1,x 1) at s
    rwa [p₀,q₀] at s
  change D p≤D q
  induction P with
  | single E => exact one E
  | tail _ E ih => exact ih.trans (one E)

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
variable {D : RestActualOriginalPhysicalEndReceipt H τ} {Q₀ : ActualNormalizedErnstPotentials H}
variable {K : Set (C30RBase H)} {d : C30RBase H→ℝ} {E T I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
variable {A : ActualFillingOriginalInteriorAndTerminalCharts (fun q : K=>d q.val) (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {R : C30RTod5ActualSameTruncationShellRoster A L I} {S₀ : Set ℝ}

/-- On a fixed real compact part of the original orbit space, the
height of every normalized admissible original filled graph is bounded
by the two original compact-window endpoint times. It is not bounded
by the growing travel time of the artificial second copy or its joins.
The same D reads both endpoint times for every later genuine filling. -/
theorem c30rTod5_the_original_compact_causal_window_bounds_the_same_old_height_independently_of_the_artificial_filling_join
    (W : C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S₀)
    (dC : Continuous d) (old : Bool×C30RBase H) (terminal : T)
    (XC : CompactSpace (ActualFillingDouble (fun q : K=>d q.val)))
    (XN : ConnectedSpace (ActualFillingDouble (fun q : K=>d q.val)))
    (U : Set (C30RBase H)) (z : SpaceModel)
    (core : C30RTod5FixedOriginalCausalWindow H z (c30rTod5FixedOriginalZeroCore D U))
    (O : Set (C30RBase H)) (Oo : IsOpen O) (OK : O⊆K) (UO : U⊆O)
    (keep : ∀ q (Q : q∈O),(⟨q,OK Q⟩ : K)∉R.baseClosed)
    (tube : ∀ x (P : x∈core.tube),H.actualOrbitProjection ⟨x,core.exterior P⟩∈O)
    (zD : H.selectedEnd.ι z∈H.outside)
    (zO : H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩∈O)
    (calm : let q := H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
      let x := (D.product (0,q)).val
      H.g x (H.T x) (H.T x)<0) :
    let X := ActualFillingDouble (fun q : K=>d q.val)
    let C := A.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel X := C.sameChartedSpace (fun q : K=>d q.val)
    let Z := W.actualWholePhysicalFill old terminal
    let q₀ := H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
    let p₀ := actualFillingDoubleIncl (fun q : K=>d q.val) true ⟨q₀,OK zO⟩
    let xₐ : H.actualOutsideOpen := ⟨H.flow.eval core.a (H.selectedEnd.ι z),H.outside_stationary core.a zD⟩
    let x_b : H.actualOutsideOpen := ⟨H.flow.eval core.b (H.selectedEnd.ι z),H.outside_stationary core.b zD⟩
    ∀ (A' : ActualSpatialMetricAtlas X) (D' : ActualFillingNativeADMAtlas A')
      (j : X→C30RTod5SignedFillIndex H T) (cj : ∀ p,A'.chart p=C.chart (j p))
      (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target)
      (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A'.chart p) (A'.chart p).source)
      (Lor : ∀ t p y,y∈(A'.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ u v,actualFillingPair4 (D'.metricAt t p (actualFillingNativeADMRead p y)) u v=graphMinkowskiPair (J u) (J v))
      (time : ∀ t p y,y∈(A'.chart p).target→((D'.metricAt t p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
      (cross : ∀ p y,y∈(A'.chart p).target→∀ i : Ix3,((D'.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0)
      (one : ∀ p y,y∈(A'.chart p).target→D'.metricAt 1 p (actualFillingNativeADMRead p y)=Z.actualTensor 1 (j p) y)
      (u : X→ᵇℝ),
      ContMDiff CutModel RModel ∞ (u:X→ℝ)→u p₀=0→D'.pressureAdmissible 1 u→
      ∀ q∈U,|c30rTod5PositiveFillingHeightOnOriginalBase K (fun q : K=>d q.val) u q|≤
        |(D.product.symm xₐ).1|+|(D.product.symm x_b).1| := by
  classical
  intro X C inst Z q₀ p₀ xₐ x_b A' D' j cj he hq Lor time cross one u uS u₀ uP q Q
  letI : CompactSpace X := XC
  letI : ConnectedSpace X := XN
  letI : ChartedSpace SpaceModel X := inst
  letI : IsManifold CutModel ∞ X := C.sameDoubleIsManifold (fun q : K=>d q.val)
  let α := c30rTod5ActualIntrinsicOldADMLapse A' D'
  let h := c30rTod5ActualIntrinsicOldADMSpatialMetric A' D'
  let Zs := c30rTod5ActualIntrinsicOldADMShift A' D'
  let K₀ := c30rTod5FixedOriginalZeroCore D U
  have ζ : ∀ x∈K₀,W.time x.val=0 := by
    rintro _ ⟨r,_,rfl⟩
    exact W.timeRead 0 r
  obtain ⟨P,PS,inP,E,Et,Eq⟩ := W.actualOldCarrierProducesEachRetainedPhysicalCopy dC old terminal
    O Oo OK keep z zD zO calm core.a core.b K₀ core.tube core.exterior tube ζ true
    A' D' j cj he hq (Lor 0) (time 0) cross one
  let x : H.actualOutsideOpen := D.product (0,q)
  have X0 : x∈K₀ := ⟨q,Q,rfl⟩
  obtain ⟨into,out⟩ := core.paths x X0
  have low := c30rLead14_original_diamond_pieces_read_as_actual_filled_pieces_in_a_retained_copy
    H.g H.timeDirection core.tube α h Zs E.τ E.q E.τC E.qC E.τD E.qD E.physical into
  have high := c30rLead14_original_diamond_pieces_read_as_actual_filled_pieces_in_a_retained_copy
    H.g H.timeDirection core.tube α h Zs E.τ E.q E.τC E.qC E.τD E.qD E.physical out
  change Relation.TransGen (actualFillingOriginalSplitPiece α h Zs 1) (E.τ xₐ.val,E.q xₐ.val) (E.τ x.val,E.q x.val) at low
  change Relation.TransGen (actualFillingOriginalSplitPiece α h Zs 1) (E.τ x.val,E.q x.val) (E.τ x_b.val,E.q x_b.val) at high
  have r₀ : E.q xₐ.val=p₀ := E.ref₀.trans (inP q₀ zO)
  have r₁ : E.q x_b.val=p₀ := E.ref₁.trans (inP q₀ zO)
  have readT (y : H.actualOutsideOpen) : E.τ y.val=(D.product.symm y).1 := by
    have r := W.timeRead (D.product.symm y).1 (D.product.symm y).2
    rw [Prod.mk.eta,D.product.apply_symm_apply] at r
    rw [Et]
    exact r
  have readQ : E.q x.val=actualFillingDoubleIncl (fun q : K=>d q.val) true ⟨q,OK (UO Q)⟩ := by
    rw [Eq,c30rTod5OriginalRetainedProductPoint_on_original_exterior]
    change P (H.actualOrbitProjection (D.product (0,q)))=_
    rw [D.orbit]
    exact inP q (UO Q)
  have native := c30rTod5_the_same_filled_graph_conormal_increases_on_its_actual_intrinsic_ADM_path_velocities
    A' D' he hq Lor time cross 1 u uS uP
  have A₀ := c30rTod5_the_actual_future_clock_of_a_smooth_graph_increases_on_its_own_native_path_chain
    α h Zs 1 u (uS.of_le (by simp)) native low
  have B₀ := c30rTod5_the_actual_future_clock_of_a_smooth_graph_increases_on_its_own_native_path_chain
    α h Zs 1 u (uS.of_le (by simp)) native high
  change E.τ xₐ.val-u (E.q xₐ.val)≤E.τ x.val-u (E.q x.val) at A₀
  change E.τ x.val-u (E.q x.val)≤E.τ x_b.val-u (E.q x_b.val) at B₀
  rw [r₀,readT xₐ,E.sameZero x X0,u₀] at A₀
  rw [r₁,readT x_b,E.sameZero x X0,u₀] at B₀
  have upper := neg_abs_le ((D.product.symm xₐ).1)
  have lower := le_abs_self ((D.product.symm x_b).1)
  have a₀ := abs_nonneg ((D.product.symm xₐ).1)
  have b₀ := abs_nonneg ((D.product.symm x_b).1)
  have all : |u (E.q x.val)|≤|(D.product.symm xₐ).1|+|(D.product.symm x_b).1| := by
    apply abs_le.mpr
    constructor <;> linarith only [A₀,B₀,upper,lower,a₀,b₀]
  rw [readQ] at all
  unfold c30rTod5PositiveFillingHeightOnOriginalBase
  rw [dite_eq_left (OK (UO Q))]
  exact all


/-- A cofinal sequence of unchanged original windows retains each of
the same fixed actual compact path tubes, all its velocities remaining
at points inside the ORIGINAL metric region. No bound on the times
spent crossing the ever later artificial joins enters this step. -/
theorem c30rTod5_each_fixed_original_causal_window_is_eventually_entirely_retained_by_the_same_cofinal_unchanged_truncations
    (D : RestActualOriginalPhysicalEndReceipt H τ) (U : Set (C30RBase H)) (UC : IsCompact U)
    (z : SpaceModel) (Z : H.R<‖z‖) (zD : H.selectedEnd.ι z∈H.outside)
    (O : ℕ→Set (C30RBase H))
    (cofinal : ∀ V : Set (C30RBase H),IsCompact V→∀ᶠ n in atTop,V⊆O n) :
    ∃ C : C30RTod5FixedOriginalCausalWindow H z (c30rTod5FixedOriginalZeroCore D U),
      ∀ᶠ n in atTop,U⊆O n ∧ H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩∈O n ∧
        ∀ (x : M) (X : x∈C.tube),H.actualOrbitProjection ⟨x,C.exterior X⟩∈O n := by
  obtain ⟨C⟩ := c30rTod5_the_fixed_actual_zero_core_has_one_original_causal_window_before_all_cutoffs D U UC z Z
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : CompactSpace C.tube := isCompact_iff_compactSpace.mp C.compact
  let f (x : C.tube) : H.actualOutsideOpen := ⟨x.val,C.exterior x.property⟩
  have fC : Continuous f := continuous_subtype_val.subtype_mk (fun x=>C.exterior x.property)
  have πC : Continuous (H.actualOrbitProjection∘f) := H.actualOrbitProjection_smooth.continuous.comp fC
  let q := H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
  refine ⟨C,?_⟩
  filter_upwards [cofinal U UC,cofinal ({q} : Set (C30RBase H)) isCompact_singleton,
    cofinal (range (H.actualOrbitProjection∘f)) (isCompact_range πC)] with n U₀ Q₀ T₀
  exact ⟨U₀,Q₀ (mem_singleton q),fun x X=>T₀ ⟨⟨x,X⟩,rfl⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_original_compact_causal_window_bounds_the_same_old_height_independently_of_the_artificial_filling_join

#print axioms EMClassification.Tod4.c30rTod5_each_fixed_original_causal_window_is_eventually_entirely_retained_by_the_same_cofinal_unchanged_truncations
