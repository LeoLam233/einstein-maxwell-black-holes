import C30RTod5OneNativeSharpFamily
import C30RTod5OriginalNormalOrientationR2
import C30RLead14RegraphPressureR3
import C30RLead14FutureClockOrientationR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [PreconnectedSpace B]

/-- A genuine future *vector* on one actual finite filled stationary
space. Its affine time component is one but no temporal hypothesis
is made on the differential of the stationary coordinate. Chart
changes carry its actual spatial velocity by their real derivative. -/
structure C30RTod5PhysicalFutureAffineColumn
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A) (s : ℝ) where
  v : B→SpaceModel→SpaceModel
  regular : ∀ p,ContinuousOn (v p) (A.chart p).target
  actualChange : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
    fderiv ℝ (A.transition p q) (A.chart p x) (v p (A.chart p x))=v q (A.chart q x)
  actualTimelike : ∀ p y,y∈(A.chart p).target→
    let G := (F.nativeSharp s).metricAt 0 p
    let z := actualFillingNativeADMRead p y
    let W := actualAxisRepack.symm ((1:ℝ),v p y)
    chartB G z W W<0

theorem c30rTod5_written_timelike_pair_does_not_vanish
    (u v : SpaceTimeModel) (U : graphMinkowskiPair u u<0) (V : graphMinkowskiPair v v<0) :
    graphMinkowskiPair u v≠0 := by
  intro E
  rcases lt_or_gt_of_ne (c30rLead14_minkowski_timelike_has_nonzero_time u U) with un|up
  · rcases lt_or_gt_of_ne (c30rLead14_minkowski_timelike_has_nonzero_time v V) with vn|vp
    · have a := graphMinkowski_same_time_pair_negative (-u) (-v) (neg_pos.mpr un) (neg_pos.mpr vn)
        ((c30rLead14_minkowski_sign_neg_read u u).2.2 ▸ U) ((c30rLead14_minkowski_sign_neg_read v v).2.2 ▸ V)
      rw [(c30rLead14_minkowski_sign_neg_read u v).2.2,E] at a
      exact (lt_irrefl 0) a
    · have a := graphMinkowski_same_time_pair_negative (-u) v (neg_pos.mpr un) vp
        ((c30rLead14_minkowski_sign_neg_read u u).2.2 ▸ U) V
      rw [(c30rLead14_minkowski_sign_neg_read u v).1,E,neg_zero] at a
      exact (lt_irrefl 0) a
  · rcases lt_or_gt_of_ne (c30rLead14_minkowski_timelike_has_nonzero_time v V) with vn|vp
    · have a := graphMinkowski_same_time_pair_negative u (-v) up (neg_pos.mpr vn) U
        ((c30rLead14_minkowski_sign_neg_read v v).2.2 ▸ V)
      rw [(c30rLead14_minkowski_sign_neg_read u v).2.1,E,neg_zero] at a
      exact (lt_irrefl 0) a
    · exact (ne_of_lt (graphMinkowski_same_time_pair_negative u v up vp U V)) E

theorem c30rTod5_written_genuine_same_future_pair_has_negative_contraction
    (u v w : SpaceTimeModel)
    (U : graphMinkowskiPair u u<0) (V : graphMinkowskiPair v v<0) (W : graphMinkowskiPair w w<0)
    (uw : graphMinkowskiPair u w<0) (vw : graphMinkowskiPair v w<0) : graphMinkowskiPair u v<0 := by
  rcases c30rLead14_minkowski_negative_pair_has_the_same_time_sign u w U W uw with p|n
  · rcases c30rLead14_minkowski_negative_pair_has_the_same_time_sign v w V W vw with q|q
    · exact graphMinkowski_same_time_pair_negative u v p.1 q.1 U V
    · exact (lt_asymm p.2 q.2).elim
  · rcases c30rLead14_minkowski_negative_pair_has_the_same_time_sign v w V W vw with q|q
    · exact (lt_asymm q.2 n.2).elim
    · have h := graphMinkowski_same_time_pair_negative (-u) (-v) (neg_pos.mpr n.1) (neg_pos.mpr q.1)
        ((c30rLead14_minkowski_sign_neg_read u u).2.2 ▸ U) ((c30rLead14_minkowski_sign_neg_read v v).2.2 ▸ V)
      rwa [(c30rLead14_minkowski_sign_neg_read u v).2.2] at h

/-- The same graph conormal is positive on every actual future
timelike direction of this same filled metric. The future choice
is propagated as a nonzero continuous scalar over the genuine
connected double. A real common timelike outer column anchors it;
no temporal condition on the stationary coordinate in the core is
assumed. The expression after the conclusion is the actual native
derivative along each original path, with its original time rate. -/
theorem c30rTod5_one_actual_future_physical_column_orients_every_true_sharp_path_from_the_same_positive_graph
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (C : C30RTod5PhysicalFutureAffineColumn A F s)
    (u : B→ℝ)
    (U : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (P : (F.nativeSharp s).pressureAdmissible 0 u)
    (Lor : ∀ p y,y∈(A.chart p).target→∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (F.G s p y) a b=graphMinkowskiPair (L a) (L b))
    (initial : ∃ p : B,
      let y := A.chart p p
      let G := (F.nativeSharp s).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1:ℝ),C.v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0) :
    ∀ p y,y∈(A.chart p).target→∀ (t : ℝ) (v : SpaceModel),
      let G := (F.nativeSharp s).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1:ℝ),C.v p y)
      let Z := actualAxisRepack.symm (t,v)
      chartB G z Z Z<0→chartB G z Z W<0→
        0<t-fderiv ℝ (u∘(A.chart p).symm) y v := by
  let w (p : B) := u∘(A.chart p).symm
  let α (p : B) (y : SpaceModel) := 1-fderiv ℝ (w p) y (C.v p y)
  have αc (p : B) : ContinuousOn (α p) (A.chart p).target := by
    have k : ContinuousOn (fderiv ℝ (w p)) (A.chart p).target :=
      ((U p).fderiv_of_isOpen (A.chart p).open_target (m:=1) (by norm_num)).continuousOn
    exact continuousOn_const.sub (k.clm_apply (C.regular p))
  have agrees (p q x : B) (X : x∈(A.chart p).source∩(A.chart q).source) :
      α p (A.chart p x)=α q (A.chart q x) := by
    let e := A.chart p
    let f := A.chart q
    let y := e x
    let V := e.target∩e.symm ⁻¹' f.source
    have Vo : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target f.open_source
    have Y : y∈V := ⟨e.map_source X.1,by
      change e.symm (e x)∈f.source
      rw [e.left_inv X.1]
      exact X.2⟩
    have h : A.transition p q y=f x := by
      change f (e.symm (e x))=f x
      rw [e.left_inv X.1]
    have W : w p=ᶠ[𝓝 y] (w q)∘(A.transition p q) := by
      filter_upwards [Vo.mem_nhds Y] with z Z
      change u (e.symm z)=u (f.symm (f (e.symm z)))
      rw [f.left_inv Z.2]
    have J := ((F.transition p q x X).differentiableAt (by norm_num)).hasFDerivAt
    have K : DifferentiableAt ℝ (w q) (A.transition p q y) := by
      rw [h]
      exact ((U q).contDiffAt (f.open_target.mem_nhds (f.map_source X.2))).differentiableAt (by norm_num)
    have chain := (K.hasFDerivAt.comp y J).fderiv
    rw [h] at chain
    have H := congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (C.v p y)) (W.fderiv_eq.trans chain)
    change fderiv ℝ (w p) y (C.v p y)=
      fderiv ℝ (w q) (f x) (fderiv ℝ (A.transition p q) y (C.v p y)) at H
    rw [C.actualChange p q x X] at H
    change 1-fderiv ℝ (w p) y (C.v p y)=1-fderiv ℝ (w q) (f x) (C.v q (f x))
    rw [H]
  let a : B→ℝ := fun x=>α x (A.chart x x)
  have ac : Continuous a := by
    rw [continuous_iff_continuousAt]
    intro x
    let e := A.chart x
    have eV : ∀ᶠ q in 𝓝 x,q∈e.source := e.open_source.mem_nhds (A.memSource x)
    have eq : a=ᶠ[𝓝 x] α x∘e :=
      eV.mono (fun q Q=>agrees q x q ⟨A.memSource q,Q⟩)
    have h : ContinuousAt (α x∘e) x :=
      ((αc x).continuousAt (e.open_target.mem_nhds (e.map_source (A.memSource x)))).comp
        (e.continuousOn.continuousAt (e.open_source.mem_nhds (A.memSource x)))
    exact h.congr_of_eventuallyEq eq
  have native (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      let G := (F.nativeSharp s).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let h := actualFillingNativeGraphSlope A u p
      let n := stationaryGraphNormalCoord G h z
      (chartB G z n n=(-1:ℝ)) ∧
        (∀ (r : ℝ) (v : SpaceModel), chartB G z n (actualAxisRepack.symm (r,v))=
          -(r-fderiv ℝ (w p) y v)/Real.sqrt (stationaryGraphPressure G h z)) ∧
        ∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
          ∀ a b,chartB G z a b=graphMinkowskiPair (L a) (L b) := by
    intro G z h n
    have gread : G z=F.G s p y := F.nativeSharpReadsAllOriginalMetricSlots s 0 p y
    have gS : (G z).transpose=G z := by rw [gread]; exact F.symmetric s p y Y
    have d : IsUnit (G z).det := by rw [gread]; exact isUnit_iff_ne_zero.mpr (F.negative s p y Y).ne
    have gI : ((G z)⁻¹).transpose=(G z)⁻¹ := by rw [Matrix.transpose_nonsing_inv,gS]
    obtain ⟨L,E⟩ := Lor p y Y
    refine ⟨actualGraph_written_same_physical_normal_is_unit G h z gS d gI (P p y Y),?_,L,?_⟩
    · intro r v
      unfold n
      rw [actualGraph_written_same_physical_normal_lowering G h z gS d]
      have H : h z=fun i=>fderiv ℝ (w p) y (endUnitAxis i) := by
        funext i
        change fderiv ℝ (w p) (actualAxisRepack (actualAxisRepack.symm ((0:ℝ),y))).2 (endUnitAxis i)=_
        rw [ContinuousLinearEquiv.apply_symm_apply]
      rw [H,c30rLead14_actual_graph_conormal_coordinates_read_native_derivative]
    · intro a b
      exact (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator G z a b gS).symm.trans
        ((congrArg (fun Q : Matrix Ix4 Ix4 ℝ=>actualFillingPair4 Q a b) gread).trans (E a b))
  have nozero (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) : α p y≠0 := by
    obtain ⟨nT,eval,L,Lg⟩ := native p y Y
    have kt := C.actualTimelike p y Y
    dsimp only at kt
    have E := eval 1 (C.v p y)
    rw [Lg] at nT kt E
    intro Z
    change 1-fderiv ℝ (w p) y (C.v p y)=0 at Z
    rw [Z,neg_zero,zero_div] at E
    exact c30rTod5_written_timelike_pair_does_not_vanish _ _ (by rw [nT]; norm_num) kt E
  have point (p : B) : a p≠0 := nozero p (A.chart p p) ((A.chart p).map_source (A.memSource p))
  have start : ∃ p,0<a p := by
    obtain ⟨p,TT,WT⟩ := initial
    let y := A.chart p p
    have Y : y∈(A.chart p).target := (A.chart p).map_source (A.memSource p)
    obtain ⟨nT,eval,L,Lg⟩ := native p y Y
    let G := (F.nativeSharp s).metricAt 0 p
    let z := actualFillingNativeADMRead p y
    let n := stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A u p) z
    let W := actualAxisRepack.symm ((1:ℝ),C.v p y)
    have Taxis : actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))=eAxis 0 := by
      apply actualAxisRepack.injective
      rw [ContinuousLinearEquiv.apply_symm_apply,actual_axisRepack_axis0]
    have nT' : chartB G z n (eAxis 0)<0 := by
      rw [←Taxis,eval 1 0,map_zero,sub_zero]
      exact div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (P p y Y))
    have Wsq : chartB G z W W<0 := C.actualTimelike p y Y
    rw [Lg] at nT Wsq TT nT' WT
    have neg := c30rTod5_written_genuine_same_future_pair_has_negative_contraction _ _ _
      (by rw [nT]; norm_num) Wsq TT nT' WT
    rw [←Lg,eval 1 (C.v p y)] at neg
    have q := (div_lt_iff₀ (Real.sqrt_pos.mpr (P p y Y))).mp neg
    rw [zero_mul] at q
    exact ⟨p,neg_lt_zero.mp q⟩
  have pos : ∀ x,0<a x := by
    obtain ⟨p,p₀⟩ := start
    intro x
    by_contra! x₀
    obtain ⟨q,_,q₀⟩ := (isPreconnected_univ.image a ac.continuousOn).Icc_subset
      (mem_image_of_mem a (mem_univ x)) (mem_image_of_mem a (mem_univ p)) ⟨x₀,p₀.le⟩
    exact point q q₀
  intro p y Y t v G z W Z ZT ZW
  let x := (A.chart p).symm y
  have Lx : x∈(A.chart p).source := (A.chart p).map_target Y
  have ey : A.chart p x=y := (A.chart p).right_inv Y
  have ep : α p y=a x := by
    have E := agrees p x x ⟨Lx,A.memSource x⟩
    rwa [ey] at E
  obtain ⟨nT,eval,L,Lg⟩ := native p y Y
  let n := stationaryGraphNormalCoord G (actualFillingNativeGraphSlope A u p) z
  have apos : 0<α p y := by rw [ep]; exact pos x
  have nW : chartB G z n W<0 := by
    rw [eval 1 (C.v p y)]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr apos) (Real.sqrt_pos.mpr (P p y Y))
  have WS : chartB G z W W<0 := C.actualTimelike p y Y
  rw [Lg] at nT ZT WS nW ZW
  have C' := c30rTod5_written_genuine_same_future_pair_has_negative_contraction _ _ _
    (by rw [nT]; norm_num) ZT WS nW ZW
  rw [←Lg,eval t v] at C'
  have q := (div_lt_iff₀ (Real.sqrt_pos.mpr (P p y Y))).mp C'
  rw [zero_mul] at q
  exact neg_lt_zero.mp q

#print axioms c30rTod5_one_actual_future_physical_column_orients_every_true_sharp_path_from_the_same_positive_graph
end
end EMClassification.Tod4
