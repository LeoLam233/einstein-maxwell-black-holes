import C30RTod5OnePhysicalFutureColumnOrientsTheWholeTrueSharpGraphWithoutTemporalStationaryTimeR3
import C30RTod5OneTrueOriginalDiamondControlsAllActualSharpHeightTailsR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [PreconnectedSpace B]

/-- One genuine timed curve in the physical stationary product.
At each interior parameter its own actual coordinate velocity
is read in a native room of the same filled metric. Different
points, and different pieces of a path, may use different rooms. -/
structure C30RTod5SharpFilledTimedPathPiece
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (C : C30RTod5PhysicalFutureAffineColumn A F s) (a b : ℝ×B) where
  c : ℝ→ℝ×B
  continuity : ContinuousOn c (Icc (0:ℝ) 1)
  first : c 0=a
  last : c 1=b
  native : ∀ r∈Ioo (0:ℝ) 1,∃ p,
    let x := (c r).2
    let z := actualFillingNativeADMRead p (A.chart p x)
    let G := (F.nativeSharp s).metricAt 0 p
    let W := actualAxisRepack.symm ((1:ℝ),C.v p (A.chart p x))
    let f := (A.chart p)∘Prod.snd∘c
    let θ := Prod.fst∘c
    let X := actualAxisRepack.symm (deriv θ r,(fderiv ℝ f r) 1)
    x∈(A.chart p).source ∧ DifferentiableAt ℝ θ r ∧ DifferentiableAt ℝ f r ∧
      chartB G z X X<0 ∧ chartB G z X W<0

def C30RTod5TrueSharpFilledTimelikeChain
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (C : C30RTod5PhysicalFutureAffineColumn A F s) (a b : ℝ×B) : Prop :=
  Relation.ReflTransGen (fun a b=>Nonempty (C30RTod5SharpFilledTimedPathPiece A F s C a b)) a b

/-- The real stationary defining function increases on a true
timed curve when read through any of its actual spatial charts.
The proof differentiates the composition, not an abstract path
certificate carrying a second coordinate speed. -/
theorem c30rTod5_the_actual_sharp_graph_clock_is_monotone_on_one_true_filled_timed_piece
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (C : C30RTod5PhysicalFutureAffineColumn A F s)
    (u : B→ℝ) (uC : Continuous u)
    (U : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (price : ∀ p y,y∈(A.chart p).target→∀ (t : ℝ) (v : SpaceModel),
      let G := (F.nativeSharp s).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1:ℝ),C.v p y)
      let Z := actualAxisRepack.symm (t,v)
      chartB G z Z Z<0→chartB G z Z W<0→0<t-fderiv ℝ (u∘(A.chart p).symm) y v)
    {a b : ℝ×B} (K : C30RTod5SharpFilledTimedPathPiece A F s C a b) :
    a.1-u a.2≤b.1-u b.2 := by
  let ψ := fun r=>(K.c r).1-u ((K.c r).2)
  have cont : ContinuousOn ψ (Icc (0:ℝ) 1) :=
    (continuous_fst.comp_continuousOn K.continuity).sub
      ((uC.comp continuous_snd).comp_continuousOn K.continuity)
  have localPrice (r : ℝ) (R : r∈Ioo (0:ℝ) 1) :
      DifferentiableAt ℝ ψ r ∧ 0<deriv ψ r := by
    obtain ⟨p,H⟩ := K.native r R
    let e := A.chart p
    let x := (K.c r).2
    let y := e x
    let θ := Prod.fst∘K.c
    let f := e∘Prod.snd∘K.c
    let w := u∘e.symm
    obtain ⟨X,dθ,df,time,orient⟩ := H
    have Y : y∈e.target := e.map_source X
    have dw : DifferentiableAt ℝ w (f r) :=
      ((U p).contDiffAt (e.open_target.mem_nhds Y)).differentiableAt (by norm_num)
    have rI : Icc (0:ℝ) 1∈𝓝 r :=
      mem_of_superset (isOpen_Ioo.mem_nhds R) Ioo_subset_Icc_self
    have c : ContinuousAt (Prod.snd∘K.c) r :=
      (continuous_snd.comp_continuousOn K.continuity).continuousAt rI
    have eq : w∘f=ᶠ[𝓝 r] (fun r=>u ((K.c r).2)) := by
      filter_upwards [c.tendsto.eventually (e.open_source.mem_nhds X)] with z Z
      change u (e.symm (e ((K.c z).2)))=u ((K.c z).2)
      have Xz : (K.c z).2∈e.source := Z
      rw [e.left_inv Xz]
    have du : HasFDerivAt (fun r=>u ((K.c r).2))
        ((fderiv ℝ w (f r)).comp (fderiv ℝ f r)) r :=
      (dw.hasFDerivAt.comp r df.hasFDerivAt).congr_of_eventuallyEq eq.symm
    have dψ : HasDerivAt ψ (deriv θ r-fderiv ℝ w y ((fderiv ℝ f r) 1)) r :=
      dθ.hasDerivAt.sub du.hasDerivAt
    refine ⟨dψ.differentiableAt,?_⟩
    rw [dψ.deriv]
    exact price p y Y (deriv θ r) ((fderiv ℝ f r) 1) time orient
  have M : MonotoneOn ψ (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cont
    · intro r R
      rw [interior_Icc] at R
      exact (localPrice r R).1.differentiableWithinAt
    · intro r R
      rw [interior_Icc] at R
      exact (localPrice r R).2.le
  have E := M (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    (show (0:ℝ)≤1 by norm_num)
  simpa only [ψ,K.first,K.last] using E

/-- The graph height bounds used for a fixed sharp filling are now
the original physical arrival times of its true two-way paths.
A reference timelike column gives the common time orientation.
No strict old inverse-time inequality in the unchanged sharp core
and no freely chosen positive sign of the unknown graph are used. -/
theorem c30rTod5_the_same_two_way_future_sharp_filling_paths_bound_every_normalized_maximal_height
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (C : C30RTod5PhysicalFutureAffineColumn A F s)
    (u : B→ℝ) (uC : Continuous u)
    (U : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (P : (F.nativeSharp s).pressureAdmissible 0 u)
    (Lor : ∀ p y,y∈(A.chart p).target→∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (F.G s p y) a b=graphMinkowskiPair (L a) (L b))
    (initial : ∃ p : B,
      let y := A.chart p p
      let G := (F.nativeSharp s).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1:ℝ),C.v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
    (ref : B) (normalization : u ref=0) (a b : ℝ)
    (paths : ∀ x,C30RTod5TrueSharpFilledTimelikeChain A F s C (a,ref) (0,x) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F s C (0,x) (b,ref)) :
    ∀ x,u x∈Icc (-b) (-a) := by
  let h := fun z : ℝ×B=>z.1-u z.2
  have price := c30rTod5_one_actual_future_physical_column_orients_every_true_sharp_path_from_the_same_positive_graph
    A F s C u U P Lor initial
  have P' {v w : ℝ×B} (K : C30RTod5TrueSharpFilledTimelikeChain A F s C v w) : h v≤h w := by
    induction K with
    | refl => rfl
    | tail _ Z IH =>
      obtain ⟨Z⟩ := Z
      exact IH.trans (c30rTod5_the_actual_sharp_graph_clock_is_monotone_on_one_true_filled_timed_piece
        A F s C u uC U price Z)
  intro x
  obtain ⟨L,R⟩ := paths x
  have first := P' L
  have last := P' R
  change a-u ref≤0-u x at first
  change 0-u x≤b-u ref at last
  rw [normalization,sub_zero,zero_sub] at first last
  exact ⟨by linarith only [last],by linarith only [first]⟩

#print axioms c30rTod5_the_actual_sharp_graph_clock_is_monotone_on_one_true_filled_timed_piece
#print axioms c30rTod5_the_same_two_way_future_sharp_filling_paths_bound_every_normalized_maximal_height
end
end EMClassification.Tod4
