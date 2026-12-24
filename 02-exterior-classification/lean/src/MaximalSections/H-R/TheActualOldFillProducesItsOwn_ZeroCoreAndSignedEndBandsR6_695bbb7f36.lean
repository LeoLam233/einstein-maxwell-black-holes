import C30RTod5TheTwoActualRetainedPagesAndAllOriginalBandsUseOneTrueNormalizedHeightFootprintR2
import C30RTod5TheOneTrueSignedBandPaysItsWholeContinuousPhysicalDirectionalPathBookR5
import C30RTod5TheSamePhysicalBandsAndTheirUnrotatedOuterLineProduceTheActualOldMaximalSeedWithoutAnExtraBridge
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Metrizable.Uniformity
 
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

def c30rTod5FixedOriginalZeroCore (D : RestActualOriginalPhysicalEndReceipt H τ)
    (U : Set (C30RBase H)) : Set H.outside :=
  (fun q : C30RBase H => D.product (0,q)) '' U

/-- Only original spacetime data enter the window. In particular, its
choice is made before selecting any receding cutoff, auxiliary doubling,
or physical homotopy. -/
structure C30RTod5FixedOriginalCausalWindow
    (H : ClassificationInput (M:=M) (S:=S)) (z : SpaceModel) (K : Set H.outside) where
  a : ℝ
  b : ℝ
  tube : Set M
  compact : IsCompact tube
  exterior : tube⊆H.outside
  paths : ∀ q∈K,
    actualGraphTrueTimelikeConnectsOn H.g H.timeDirection tube (H.flow.eval a (H.selectedEnd.ι z)) q.val ∧
    actualGraphTrueTimelikeConnectsOn H.g H.timeDirection tube q.val (H.flow.eval b (H.selectedEnd.ι z))

theorem c30rTod5_the_fixed_actual_zero_core_has_one_original_causal_window_before_all_cutoffs
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    (U : Set (C30RBase H)) (UC : IsCompact U) (z : SpaceModel) (Z : H.R<‖z‖) :
    Nonempty (C30RTod5FixedOriginalCausalWindow H z (c30rTod5FixedOriginalZeroCore D U)) := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  let f := fun q : C30RBase H=>D.product (0,q)
  have fC : Continuous f := D.productSmooth.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨a,b,L,LC,LD,h⟩ :=
    H.actualGraph_the_original_compact_core_and_one_true_outer_line_pay_a_fixed_compact_timelike_path_window
      z Z (c30rTod5FixedOriginalZeroCore D U) (UC.image fC)
  exact ⟨⟨a,b,L,LC,LD,h⟩⟩

private theorem C30RTod5FixedOriginalCausalWindow.readsActualCorePaths
    {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
    {z : SpaceModel} {K : Set H.outside} (C : C30RTod5FixedOriginalCausalWindow H z K)
    (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B) (Z : (x : B)→ActualFillingWrittenVector x)
    (p : B) (P : C30RLead14RetainedPhysicalCopy H z C.a C.b C.tube K A h Z p) :
    ∃ d≥0,C30RLead14ActualFilledCorePaths A h Z p ((fun q : H.outside=>P.q q.val) '' K) d := by
  let f (t : ℝ) := H.flow.eval t (H.selectedEnd.ι z)
  let d := |P.τ (f C.a)|+|P.τ (f C.b)|
  have da : -d≤P.τ (f C.a) := by
    have a := neg_abs_le (P.τ (f C.a))
    dsimp only [d]
    linarith only [a,abs_nonneg (P.τ (f C.b))]
  have db : P.τ (f C.b)≤d := by
    have b := le_abs_self (P.τ (f C.b))
    dsimp only [d]
    linarith only [b,abs_nonneg (P.τ (f C.a))]
  refine ⟨d,add_nonneg (abs_nonneg _) (abs_nonneg _),?_⟩
  rintro _ ⟨q,Q,rfl⟩
  obtain ⟨u,v⟩ := C.paths q Q
  have U := c30rLead14_original_diamond_pieces_read_as_actual_filled_pieces_in_a_retained_copy
    H.g H.timeDirection C.tube A h Z P.τ P.q P.τC P.qC P.τD P.qD P.physical u
  have V := c30rLead14_original_diamond_pieces_read_as_actual_filled_pieces_in_a_retained_copy
    H.g H.timeDirection C.tube A h Z P.τ P.q P.τC P.qC P.τD P.qD P.physical v
  rw [P.sameZero q Q,P.ref₀] at U
  rw [P.sameZero q Q,P.ref₁] at V
  change Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (P.τ (f C.a),p) (0,P.q q.val) at U
  change Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (0,P.q q.val) (P.τ (f C.b),p) at V
  constructor
  · rcases da.eq_or_lt with E|E
    · simpa only [←E] using U
    · exact (Relation.TransGen.single
        (c30rLead14_actual_timelike_reference_orbit_supplies_waiting A h Z p (-d) (P.τ (f C.a)) E P.wait)).trans U
  · rcases db.eq_or_lt with E|E
    · simpa only [E] using V
    · exact V.tail (c30rLead14_actual_timelike_reference_orbit_supplies_waiting A h Z p (P.τ (f C.b)) d E P.wait)

variable {T E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
variable {Y : I→Type*} [∀ i,TopologicalSpace (Y i)] [∀ i,ChartedSpace E (Y i)]
  [∀ i,IsManifold (𝓘(ℝ,E)) ∞ (Y i)] [∀ i,Nonempty (Y i)] [∀ i,CompactSpace (Y i)]
variable {D : RestActualOriginalPhysicalEndReceipt H τ} {Q₀ : ActualNormalizedErnstPotentials H}
variable {K : Set (C30RBase H)} {d : C30RBase H→ℝ}
variable {A : ActualFillingOriginalInteriorAndTerminalCharts (fun q : K=>d q.val) (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {R : C30RTod5ActualSameTruncationShellRoster A L I} {S₀ : Set ℝ}

/-- Native old maximal seed on the very same physical double used
by the sharp homotopy. The two old copies, their volume and their
path book are all derived, not supplied independently. The only
outer crossing is a finite band in this filling: its travel cost
need not be uniform under any later cofinal exhaustion. -/
theorem c30rTod5_the_fixed_original_causal_window_and_same_material_end_bands_produce_the_actual_old_maximal_seed
    (W : C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S₀)
    (dC : Continuous d) (old : Bool×C30RBase H) (terminal : T)
    (XC : CompactSpace (ActualFillingDouble (fun q : K=>d q.val))) (XN : ConnectedSpace (ActualFillingDouble (fun q : K=>d q.val))) (XT : T2Space (ActualFillingDouble (fun q : K=>d q.val))) (XS : SecondCountableTopology (ActualFillingDouble (fun q : K=>d q.val)))
    (U₀ : Set (C30RBase H)) (z : SpaceModel)
    (core : C30RTod5FixedOriginalCausalWindow H z (c30rTod5FixedOriginalZeroCore D U₀))
    (O : Set (C30RBase H)) (Oo : IsOpen O) (OK : O⊆K)
    (keep : ∀ q (Q : q∈O),(⟨q,OK Q⟩ : K)∉R.baseClosed)
    (tube : ∀ x (P : x∈core.tube),H.actualOrbitProjection ⟨x,core.exterior P⟩∈O)
    (zD : H.selectedEnd.ι z∈H.outside)
    (zO : H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩∈O)
    (calm : let q := H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
      let x := (D.product (0,q)).val
      H.g x (H.T x) (H.T x)<0)
    (U : Set K) (UC : IsCompact U) (Uin : ∀ q∈U,q.val∈O)
    (Uread : (Subtype.val : K→C30RBase H) '' U=U₀)
    (P : ∀ i,StationaryFlow (Y i))
    (PS : ∀ i,ContMDiff (RModel.prod (𝓘(ℝ,E))) (𝓘(ℝ,E)) ∞ (fun w : ℝ×Y i=>(P i).eval w.1 w.2))
    (G : ∀ i,ℝ×Y i→(ActualFillingDouble (fun q : K=>d q.val))) (V : ∀ i,Opens (ℝ×Y i))
    (covers : ∀ i,Icc (0:ℝ) 1×ˢ(univ : Set (Y i))⊆V i)
    (m : I→ℝ→ℝ) (mS : ∀ i,ContDiff ℝ ∞ (m i))
    (front : ∀ i y,(G i (0,y)).val.2∈U)
    (all : ∀ x : (ActualFillingDouble (fun q : K=>d q.val)),x.val.2∈U ∨ ∃ (i : I) (w : ℝ×Y i),w.1∈Icc (0:ℝ) 1∧G i w=x)
    (i₀ : I) (y₀ : Y i₀) (rot : ∀ t,(P i₀).eval t y₀=y₀) :
    let C := A.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel (ActualFillingDouble (fun q : K=>d q.val)) := C.sameChartedSpace (fun q : K=>d q.val)
    let Z := W.actualWholePhysicalFill old terminal
    let q₀ := H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
    let p (b : Bool) := actualFillingDoubleIncl (fun q : K=>d q.val) b ⟨q₀,OK zO⟩
    G i₀ (0,y₀)=p true→G i₀ (1,y₀)=p false→
    (∀ i,ContMDiffOn (RModel.prod (𝓘(ℝ,E))) CutModel ∞ (G i) (V i)) →
    (∀ i (w : ℝ×Y i),w∈Icc (0:ℝ) 1×ˢ(univ : Set (Y i))→
      ∃ j,G i w∈(C.chart j).source ∧
        let Y₀ : E := mfderiv RModel (𝓘(ℝ,E)) (fun t : ℝ=>(P i).eval t w.2) 0 (1:ℝ)
        let v : SpaceModel := (-m i w.1) • (mfderiv (RModel.prod (𝓘(ℝ,E))) CutModel (G i) w (0,Y₀))
        let vv := actualAxisRepack.symm ((1:ℝ),mfderiv CutModel CutModel (C.chart j) (G i w) v)
        actualFillingPair4 (Z.actualTensor 1 j ((C.chart j) (G i w))) vv vv<0) →
    ∃ (j : (ActualFillingDouble (fun q : K=>d q.val))→C30RTod5SignedFillIndex H T) (J : ∀ x,x∈(C.chart (j x)).source),
      let A' := ((Z.originalReferenceBookWithin W.one).asPrescribedStationaryCoordinateBook j J).ownSpatialAtlas
      ∃ F : C30RTod5ActualSameFillingSharpFamily A',
      (∀ x,A'.chart x=C.chart (j x)) ∧
      (∀ (q : K) (b : Bool),0<d q.val→j (actualFillingDoubleIncl (fun q : K=>d q.val) b q)=.inl (b,q.val)) ∧
      (∀ s∈S₀,∀ x y,F.G s x y=Z.actualTensor s (j x) y) ∧
      (∀ p i j,ContDiffOn ℝ ∞ (fun w : ℝ×SpaceModel=>F.G w.1 p w.2 i j)
         (S₀×ˢ(A'.chart p).target)) ∧
      ∃ (D' : ActualFillingNativeADMAtlas A') (u : (ActualFillingDouble (fun q : K=>d q.val))→ᵇℝ),
        (∀ x y,D'.metricAt 1 x (actualFillingNativeADMRead x y)=F.G 1 x y) ∧
        (∀ t x y,y∈(A'.chart x).target→((D'.metricAt t x (actualFillingNativeADMRead x y))⁻¹) 0 0<0) ∧
        (∀ x y,y∈(A'.chart x).target→∀ i : Ix3,((D'.metricAt 0 x (actualFillingNativeADMRead x y))⁻¹) i.succ 0=0) ∧
        (∀ t x y,y∈(A'.chart x).target→∃ E : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
          ∀ u v,actualFillingPair4 (D'.metricAt t x (actualFillingNativeADMRead x y)) u v=
            graphMinkowskiPair (E u) (E v)) ∧
        (∀ s∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A' D' (p true) s) ∧
        C30RTod5ActualNormalizedSharpZero F (p true) 1 u := by
  classical
  intro C xAtlas Z q₀ p Hr Hf GS sign
  letI : CompactSpace (ActualFillingDouble (fun q : K=>d q.val)) := XC
  letI : ConnectedSpace (ActualFillingDouble (fun q : K=>d q.val)) := XN
  letI : T2Space (ActualFillingDouble (fun q : K=>d q.val)) := XT
  letI : SecondCountableTopology (ActualFillingDouble (fun q : K=>d q.val)) := XS
  letI : ChartedSpace SpaceModel (ActualFillingDouble (fun q : K=>d q.val)) := xAtlas
  letI : IsManifold CutModel ∞ (ActualFillingDouble (fun q : K=>d q.val)) := C.sameDoubleIsManifold (fun q : K=>d q.val)
  letI : PseudoMetricSpace (ActualFillingDouble (fun q : K=>d q.val)) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ActualFillingDouble (fun q : K=>d q.val))
  letI : MeasurableSpace (ActualFillingDouble (fun q : K=>d q.val)) := borel (ActualFillingDouble (fun q : K=>d q.val))
  letI : BorelSpace (ActualFillingDouble (fun q : K=>d q.val)) := ⟨rfl⟩
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : T2Space (C30RBase H) := H.actualOutsideOrbitT2
  obtain ⟨j,J,jOriginal⟩ :=
    c30rTod5_the_true_signed_filling_provides_one_center_selection_preserving_both_original_copies A L
      (fun q Q=>W.nativeEnter q.val q Q (mem_extChartAt_source q.val))
  let A' := ((Z.originalReferenceBookWithin W.one).asPrescribedStationaryCoordinateBook j J).ownSpatialAtlas
  obtain ⟨F,cj,joint,read,lor,_⟩ := Z.genuineSharpOnTheSamePrescribedNativeCharts W.one j J
  have same (s : ℝ) (ss : s∈S₀) (x : (ActualFillingDouble (fun q : K=>d q.val))) (y : SpaceModel) : F.G s x y=Z.actualTensor s (j x) y :=
    (F.nativeSharpReadsAllOriginalMetricSlots s 0 x y).symm.trans (read s ss x y 0)
  have tm (x : (ActualFillingDouble (fun q : K=>d q.val))) (y : SpaceModel) (Yx : y∈(A'.chart x).target) : ((F.G 1 x y)⁻¹) 0 0<0 := by
    have Y' : y∈(C.chart (j x)).target := cj x ▸ Yx
    let e := C.chart (j x)
    have X' := W.actualOriginalClockIsTemporalOnTheWholePhysicalDouble old terminal (j x) (e.symm y) (e.map_target Y')
    change ((Z.actualTensor 1 (j x) (e (e.symm y)))⁻¹) 0 0<0 at X'
    rw [e.right_inv Y'] at X'
    rw [same 1 W.one x y]
    exact X'
  have chart (x : (ActualFillingDouble (fun q : K=>d q.val))) : A'.chart x∈IsManifold.maximalAtlas CutModel ∞ (ActualFillingDouble (fun q : K=>d q.val)) := by
    rw [cj x]
    exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨j x,rfl⟩
  have he (x : (ActualFillingDouble (fun q : K=>d q.val))) : ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart x).symm (A'.chart x).target :=
    contMDiffOn_symm_of_mem_maximalAtlas (chart x)
  have hq (x : (ActualFillingDouble (fun q : K=>d q.val))) : ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A'.chart x) (A'.chart x).source :=
    contMDiffOn_of_mem_maximalAtlas (chart x)
  letI : IsLocallyFiniteMeasure A'.volume := A'.volume_locallyFinite
  letI : IsFiniteMeasure A'.volume := ⟨isCompact_univ.measure_lt_top⟩
  obtain ⟨D',_,one,temporal,cross,frames⟩ :=
    c30rTod5_the_stationary_sharp_filling_at_one_produces_its_own_original_ADM_atlas_and_exact_old_homotopy
      A' F tm (lor 1 W.one)
  have oneZ (x : (ActualFillingDouble (fun q : K=>d q.val))) (y : SpaceModel) (T : y∈(A'.chart x).target) :
      D'.metricAt 1 x (actualFillingNativeADMRead x y)=Z.actualTensor 1 (j x) y :=
    (one x y).trans (same 1 W.one x y)
  let α := c30rTod5ActualIntrinsicOldADMLapse A' D'
  let h := c30rTod5ActualIntrinsicOldADMSpatialMetric A' D'
  let Zs := c30rTod5ActualIntrinsicOldADMShift A' D'
  let K₀ := c30rTod5FixedOriginalZeroCore D U₀
  have kzero : ∀ x∈K₀,W.time x.val=0 := by
    rintro _ ⟨q,_,rfl⟩
    exact W.timeRead 0 q
  have kread : (fun q : K=>D.product (0,q.val)) '' U=K₀ := by
    change _=(fun q : C30RBase H=>D.product (0,q)) '' U₀
    rw [←Uread,image_image] <;> rfl
  have patht (b : Bool) :=
    W.actualOldCarrierProducesEachRetainedPhysicalCopy dC old terminal O Oo OK keep z zD zO calm
      core.a core.b K₀ core.tube core.exterior tube kzero b A' D' j cj he hq (frames 0) (temporal 0) cross oneZ
  choose Jp src incl pack using patht
  choose Epath Etime Eread using pack
  have page (b : Bool) (q : K) (Q : q∈U) : Jp b q.val=actualFillingDoubleIncl (fun q : K=>d q.val) b q := by
    have S := incl b q.val (Uin q Q)
    exact S
  have xref (b : Bool) : Jp b q₀=p b := incl b q₀ zO
  obtain ⟨_,_,Jfoot,attach,complete,fwd,bwd,unrot⟩ :=
    c30rTod5_the_actual_original_zero_cut_is_the_whole_two_page_core_footprint_for_the_same_material_path_book
      D W.time W.timeRead U UC (fun b=>Jp b) page q₀ G P front all i₀ y₀ rot
      (Hr.trans (xref true).symm) (Hf.trans (xref false).symm)
  have exactADM :=
    c30rTod5_the_same_actual_filled_ADM_pair_uses_each_prescribed_physical_room_and_its_true_tangent_columns
      C Z 1 W.one A' D' j cj he hq (frames 0) (temporal 0) cross oneZ
  have Eb (i : I) :
      ∃ B : C30RLead14FilledPhysicalBand α h Zs (Y i),
        B.point=(fun y w=>G i (w.2,(P i).eval w.1 y)) := by
    have B := c30rTod5_the_actual_signed_end_band_automatically_has_the_whole_native_path_book_from_its_own_timelike_phase
      C Z 1 W.one α h Zs exactADM (P i) (PS i) (G i) (V i) (covers i) (GS i) (m i) (mS i)
    obtain ⟨Q,PQ,_⟩ := B (fun w Y=>by
      obtain ⟨k,Xk,S⟩ := sign i w Y
      let v : SpaceModel := (-m i w.1) •
        (mfderiv (RModel.prod (𝓘(ℝ,E))) CutModel (G i) w (0,mfderiv RModel (𝓘(ℝ,E)) (fun t : ℝ=>(P i).eval t w.2) 0 (1:ℝ)))
      change filledADMShiftPair (α (G i w)) (h (G i w)) (Zs (G i w)) 1 (1,v) (1,v)<0
      rw [exactADM k (G i w) Xk (1,v) (1,v)]
      exact S)
    exact ⟨Q,PQ⟩
  choose B BP using Eb
  let Jq := ((fun q : H.outside=>(Epath true).q q.val) '' K₀) ∪
    ((fun q : H.outside=>(Epath false).q q.val) '' K₀)
  have pageImage (b : Bool) (u : K) (Uu : u∈U) :
      (Epath b).q (D.product (0,u.val)).val=actualFillingDoubleIncl (fun q : K=>d q.val) b u := by
    rw [Eread b,c30rTod5OriginalRetainedProductPoint_on_original_exterior,D.orbit]
    exact page b u Uu
  have imageBack (b : Bool) (x : ActualFillingDouble (fun q : K=>d q.val))
      (X : x∈(fun q : H.outside=>(Epath b).q q.val) '' K₀) : x.val.2∈U := by
    obtain ⟨q,hq,eq⟩ := X
    rw [←kread] at hq
    obtain ⟨u,Uu,Qu⟩ := hq
    have E := (pageImage b u Uu).symm.trans ((congrArg (fun r : H.outside=>(Epath b).q r.val) Qu).trans eq)
    exact (congrArg (fun r : ActualFillingDouble (fun q : K=>d q.val)=>r.val.2) E) ▸ Uu
  have imageInto (b : Bool) (q : K) (Q : q∈U) :
      actualFillingDoubleIncl (fun q : K=>d q.val) b q∈(fun u : H.outside=>(Epath b).q u.val) '' K₀ := by
    refine ⟨D.product (0,q.val),?_,pageImage b q Q⟩
    rw [←kread]
    exact ⟨q,Q,rfl⟩
  have Jset : Jq={x : ActualFillingDouble (fun q : K=>d q.val) | x.val.2∈U} := by
    ext x
    constructor
    · intro X
      rcases X with X|X
      · exact imageBack true x X
      · exact imageBack false x X
    · intro X
      obtain ⟨⟨b,q⟩,eq⟩ := x.property
      have E : actualFillingDoubleIncl (fun q : K=>d q.val) b q=x := Subtype.ext eq
      have qread : q=x.val.2 := congrArg Prod.snd eq
      have Q : q∈U := qread.symm ▸ X
      cases b with
      | false => exact Or.inr (E ▸ imageInto false q Q)
      | true => exact Or.inl (E ▸ imageInto true q Q)
  have joined : ∀ i (y : Y i) t,(B i).point y (t,0)∈Jq := by
    intro i y t
    rw [BP i,Jset]
    exact front i ((P i).eval t y)
  have entire : ∀ x,x∈Jq ∨ ∃ (i : I) (y : Y i) (t r : ℝ),r∈Icc (0:ℝ) 1 ∧ (B i).point y (t,r)=x := by
    intro x
    rcases all x with Lx|⟨i,w,Rx,eq⟩
    · exact Or.inl (Jset.symm ▸ Lx)
    · exact Or.inr ⟨i,w.2,0,w.1,Rx,by simpa only [BP i,StationaryFlow.zero,Prod.mk.eta] using eq⟩
  have Brot (t r : ℝ) : (B i₀).point y₀ (t,r)=(B i₀).point y₀ (0,r) := by
    simpa only [BP i₀] using unrot t r
  obtain ⟨k,kP,go,back⟩ :=
    (B i₀).actual_unrotated_marked_line_produces_both_real_outer_crossings α h Zs y₀ Brot
  have ends₀ : (B i₀).point y₀ (0,0)=Jp true q₀ := by simpa only [BP i₀] using fwd
  have ends₁ : (B i₀).point y₀ (0,1)=Jp false q₀ := by simpa only [BP i₀] using bwd
  rw [ends₀,ends₁] at go back
  obtain ⟨a,a₀,P₀⟩ := core.readsActualCorePaths α h Zs (Jp true q₀) (Epath true)
  obtain ⟨b,b₀,P₁⟩ := core.readsActualCorePaths α h Zs (Jp false q₀) (Epath false)
  let C₀ := max a b
  have Cpos : 0≤C₀ := a₀.trans (le_max_left _ _)
  have q₀path := c30rLead14_actual_reference_wait_extends_the_same_physical_path_book α h Zs (Jp true q₀)
    ((fun q : H.outside=>(Epath true).q q.val) '' K₀) a C₀ (le_max_left _ _) (Epath true).wait P₀
  have q₁path := c30rLead14_actual_reference_wait_extends_the_same_physical_path_book α h Zs (Jp false q₀)
    ((fun q : H.outside=>(Epath false).q q.val) '' K₀) b C₀ (le_max_right _ _) (Epath false).wait P₁
  obtain ⟨c,c₀,cap⟩ := c30rLead14_actual_finite_material_collar_cover_pays_the_whole_outer_path_book
    α h Zs Jq Y B joined entire
  obtain ⟨Ap,Hp,_⟩ :=
    c30rTod5_the_same_true_filling_produces_its_actual_intrinsic_ADM_path_fields_and_exact_graph_pair
      A' D' he hq (frames 0) (temporal 0) cross
  have hP (x : (ActualFillingDouble (fun q : K=>d q.val))) (v : SpaceModel) : 0≤h x v v := by
    by_cases V : v=0
    · rw [V,map_zero]
    · exact (Hp x v V).le
  obtain ⟨aZ,zP,shift⟩ :=
    c30rTod5_the_same_filled_ADM_pair_pays_its_one_finite_intrinsic_shift_size_for_the_actual_path_bound
      A' D' he hq frames (temporal 0) cross
  have height := c30rLead14_same_closed_filling_core_join_and_real_radial_pieces_pay_height α h Zs
    (Jp true q₀) (Jp false q₀) _ _ C₀ k c aZ kP.le c₀ zP (Epath true).wait
    q₀path q₁path (.single go) (.single back) cap Ap hP shift
  let t := C₀+k+c
  have tP : 0≤t := by dsimp only [t]; positivity
  let bound := 8*(1+aZ)*t
  have bP : 0≤bound := by dsimp only [bound]; positivity
  have size : 4*(1+aZ)*(|-t|+|t|)=bound := by rw [abs_neg,abs_of_nonneg tP]; unfold bound; ring
  have sol : ∀ s∈Icc (0:ℝ) 1,C30RLead14SmoothActualFilledMaximalHeight A' D' (p true) s := by
    rw [←xref true]
    apply c30rTod5_the_actual_old_temporal_filling_closes_its_full_smooth_shift_continuation_with_only_its_true_causal_height_price
      A' D' he hq frames (temporal 0) cross (Jp true q₀) bound bP
    intro s S u uS u₀ Pu _ x
    rw [←size]
    exact height s S u (uS.of_le (by simp)) u₀
      (c30rTod5_the_same_filled_graph_conormal_increases_on_its_actual_intrinsic_ADM_path_velocities
        A' D' he hq frames temporal cross s u uS Pu) x
  obtain ⟨u,uS,u₀,Pu,Zu⟩ := sol 1 ⟨zero_le_one,le_rfl⟩
  exact ⟨j,J,F,cj,jOriginal,same,joint,D',u,one,temporal,cross,frames,sol,
    c30rTod5_the_actual_original_height_at_full_old_shift_is_the_same_sharp_seed_at_one_on_the_same_filling
      A' D' F (p true) u he uS u₀ Pu Zu (fun x y _=>(one x y).symm)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_fixed_actual_zero_core_has_one_original_causal_window_before_all_cutoffs
#print axioms EMClassification.Tod4.c30rTod5_the_fixed_original_causal_window_and_same_material_end_bands_produce_the_actual_old_maximal_seed
