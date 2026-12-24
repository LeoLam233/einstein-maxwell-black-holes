import C30RTod5HorizontalTrueOpenBranchR3
import C30RTod5SharpContactContinuationR2
import C30RLead14ActualSmoothFillingOpens

namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap MeasureTheory
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinClifford
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology BoundedContinuousFunction ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_actual_holder_first_component_joint
    {B I : Type*} [TopologicalSpace B] [Fintype I]
    (T : ActualFillingHolderAtlas B I) (α : ℝ) (x₀ : B) (i : I) (k : Ix3) :
    Continuous (fun z : (ActualFillingNormalizedHolderDomain T α x₀)×(T.core i)=>
      (actualFillingLocalHolderFirst (T.core i) α k (z.1.val.2 i).val).val.1 z.2) := by
  let X := ActualFillingNormalizedHolderDomain T α x₀
  let P : (∀ i,ActualFillingClosedHolderJet (T.core i) α)→L[ℝ]ActualFillingClosedHolderJet (T.core i) α :=
    ContinuousLinearMap.proj i
  have p : Continuous (fun u : X=>u.val.2 i) :=
    P.continuous.comp (continuous_snd.comp continuous_subtype_val)
  have q : Continuous (fun u : X=>
      actualFillingLocalHolderFirst (T.core i) α k (u.val.2 i).val) :=
    (actualFillingLocalHolderFirst (T.core i) α k).continuous.comp (continuous_subtype_val.comp p)
  have r : Continuous (fun u : X=>(actualFillingLocalHolderFirst (T.core i) α k (u.val.2 i).val).val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp q)
  have ev : Continuous (fun z : ((T.core i)→ᵇℝ)×(T.core i)=>z.1 z.2) := continuous_eval
  exact ev.comp ((r.comp continuous_fst).prodMk continuous_snd)

private theorem c30rTod5_actual_compact_openness_from_its_physical_room_tests
    {B : Type*} [TopologicalSpace B] (K : Set B) (Kc : IsCompact K)
    (s : ℝ) (q : ℝ→B→ℝ)
    (tests : ∀ x∈K,∃ O : Set B,IsOpen O ∧ x∈O ∧ ∀ᶠ t in 𝓝 s,∀ y∈O,0<q t y) :
    ∀ᶠ t in 𝓝 s,∀ x∈K,0<q t x := by
  classical
  choose O Oo xO V using fun x : K=>tests x.val x.property
  obtain ⟨R,cover⟩ := Kc.elim_finite_subcover O Oo
    (fun x X=>mem_iUnion.mpr ⟨⟨x,X⟩,xO ⟨x,X⟩⟩)
  have simultaneous (I : Finset K) : ∀ᶠ t in 𝓝 s,∀ a∈I,∀ x∈O a,0<q t x := by
    induction I using Finset.induction_on with
    | empty => exact Eventually.of_forall (by simp)
    | @insert a I ha HI =>
      filter_upwards [V a,HI] with t A B
      intro x X
      rcases Finset.mem_insert.mp X with rfl|hx
      · exact A
      · exact B x hx
  filter_upwards [simultaneous R] with t E
  intro x X
  obtain ⟨a,ha⟩ := mem_iUnion.mp (cover X)
  obtain ⟨aR,hx⟩ := mem_iUnion.mp ha
  exact E a aR x hx

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

/-- The same normalized physical gap also when the argument of the
implicit solver is changed at an endpoint. Only the physical scalar
parameter `ρ s` occurs in its Ernst/lapse factors. -/
def c30rTod5ReadParameterSharpContactGap
    {A : ActualSpatialMetricAtlas B} (F : C30RTod5ActualSameFillingSharpFamily A)
    (L : ℝ→B→ℝ) (ρ : ℝ→ℝ) (s : ℝ) (u : B→ℝ) (x : B) : ℝ :=
  (1+ρ s)^4/4-(1-(ρ s)^2)*(L s x)^((2:ℝ)/3) /
    actualFillingCenteredNativePressure A (F.nativeSharp s) 0 x (u∘(A.chart x).symm)

private theorem c30rTod5_continuous_actual_finite_scalar_sum_at
    {X I : Type*} [TopologicalSpace X] (A : Finset I) (f : I→X→ℝ) (x : X)
    (c : ∀ i∈A,ContinuousAt (f i) x) :
    ContinuousAt (fun y : X=>∑ i∈A,f i y) x := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (continuousAt_const : ContinuousAt (fun _ : X=>(0:ℝ)) x)
  | @insert i A hi ih =>
    simp only [Finset.sum_insert hi]
    exact (c i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj=>c j (Finset.mem_insert_of_mem hj)))

attribute [local irreducible] actualFillingLocalHolderFirst actualFillingJetCarrierFirst actualFillingHolderTripleProjection

set_option diagnostics true in
/-- Openness of the strict physical comparison condition on an
entire fixed compact core. The height branch is only continuous
in the native large Hölder norm at its central parameter. The
same atlas's stored derivative slots, its true metric inverse,
and scalar pressure covariance, not a second height or lapse,
control every point in the compact comparison. -/
theorem c30rTod5_the_same_Holder_branch_preserves_its_true_strict_comparison_on_the_whole_compact_core
    {I : Type*} [Fintype I] (A : ActualSpatialMetricAtlas B)
    (F : C30RTod5ActualSameFillingSharpFamily A) (L : ℝ→B→ℝ)
    (T : ActualFillingHolderAtlas B I) (j : I→B)
    (same : ∀ i,T.chart i=A.chart (j i)) (α : ℝ) (α₀ : 0<α) (x₀ : B)
    (ρ : ℝ→ℝ) (s : ℝ) (ρC : ContinuousAt ρ s) (v : ℝ→ActualFillingNormalizedHolderDomain T α x₀)
    (vC : Tendsto v (𝓝 s) (𝓝 (v s)))
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (J : Set ℝ) (Jo : IsOpen J) (sJ : s∈J)
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
      (J×ˢ(A.chart p).target))
    (P : ∀ᶠ t in 𝓝 s,(F.nativeSharp t).pressureAdmissible 0 (v t).val.1)
    (K : Set B) (Kc : IsCompact K)
    (Lc : ∀ x∈K,ContinuousAt (fun z : ℝ×B=>L z.1 z.2) (s,x))
    (Lp : ∀ x∈K,0<L s x)
    (base : ∀ x∈K,0<c30rTod5ReadParameterSharpContactGap F L ρ s (v s).val.1 x) :
    ∀ᶠ t in 𝓝 s,∀ x∈K,0<c30rTod5ReadParameterSharpContactGap F L ρ t (v t).val.1 x := by
  classical
  let Q (t : ℝ) (x : B) := c30rTod5ReadParameterSharpContactGap F L ρ t (v t).val.1 x
  have Qread (t : ℝ) (x : B) : Q t x=c30rTod5ReadParameterSharpContactGap F L ρ t (v t).val.1 x := rfl
  change ∀ᶠ t in 𝓝 s,∀ x∈K,0<Q t x
  clear_value Q
  apply c30rTod5_actual_compact_openness_from_its_physical_room_tests K Kc s Q
  intro x X
  obtain ⟨i,Xs,xI⟩ := T.cover x
  let e := T.chart i
  let U : Set B := e.source∩e ⁻¹' interior (T.core i)
  have Uo : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_interior
  let z₀ : U := ⟨x,Xs,xI⟩
  let ι : U→T.core i := fun y=>⟨e y.val,interior_subset y.property.2⟩
  have ιc : Continuous ι := by
    apply Continuous.subtype_mk
    exact (e.continuousOn.mono inter_subset_left).restrict
  let b (w : ℝ×U) (k : Ix3) :=
    (actualFillingLocalHolderFirst (T.core i) α k ((v w.1).val.2 i).val).val.1 (ι w.2)
  have slotC : ContinuousAt (fun w : ℝ×U=>(v w.1,ι w.2)) (s,z₀) :=
    ((show ContinuousAt v s from vC).comp continuous_fst.continuousAt).prodMk
      (ιc.continuousAt.comp continuous_snd.continuousAt)
  have bC (k : Ix3) : ContinuousAt (fun w=>b w k) (s,z₀) :=
    (c30rTod5_actual_holder_first_component_joint T α x₀ i k).continuousAt.comp slotC
  have bRead (t : ℝ) (y : U) (k : Ix3) :
      b (t,y) k=(actualFillingLocalHolderFirst (T.core i) α k ((v t).val.2 i).val).val.1 (ι y) := rfl
  clear_value b
  let a (w : ℝ×U) := actualFillingTimeGraphConormal (b w)
  have aC (k : Ix4) : ContinuousAt (fun w=>a w k) (s,z₀) := by
    cases k using Fin.cases with
    | zero => exact continuousAt_const
    | succ k => exact (bC k).neg
  have hit (y : U) : e y.val∈(A.chart (j i)).target := by
    rw [←same i]
    exact T.core_in_target i (ι y).property
  let G (w : ℝ×SpaceModel) := F.G w.1 (j i) w.2
  let w (p : ℝ×U) : ℝ×SpaceModel := (p.1,(ι p.2).val)
  let Z : Set (ℝ×SpaceModel) := J×ˢ(A.chart (j i)).target
  have Zopen : IsOpen Z := Jo.prod (A.chart (j i)).open_target
  have wC : Continuous w := continuous_fst.prodMk
    (continuous_subtype_val.comp (ιc.comp continuous_snd))
  have win : w (s,z₀)∈Z := ⟨sJ,hit z₀⟩
  have inv (k l : Ix4) : ContinuousAt (fun p : ℝ×U=>(G (w p))⁻¹ k l) (s,z₀) := by
    have H := actualMatrix_inverse_coefficient_contDiffOn Z G (joint (j i))
      (fun z Zz=>(F.negative z.1 (j i) z.2 Zz.2).ne) k l
    exact (H.contDiffAt (Zopen.mem_nhds win)).continuousAt.comp wC.continuousAt
  let pressure (p : ℝ×U) := -((a p) ⬝ᵥ ((G (w p))⁻¹ *ᵥ (a p)))
  have Pc : ContinuousAt pressure (s,z₀) := by
    simp only [pressure,Matrix.mulVec,dotProduct]
    exact (c30rTod5_continuous_actual_finite_scalar_sum_at Finset.univ _ _ (fun k _=>
      (aC k).mul (c30rTod5_continuous_actual_finite_scalar_sum_at Finset.univ _ _
        (fun l _=>(inv k l).mul (aC l))))).neg
  have wC₂ (t : ℝ) (m : B) :
      ContDiffOn ℝ 2 (((v t).val.1:B→ℝ)∘(A.chart m).symm) (A.chart m).target :=
    contMDiffOn_iff_contDiffOn.mp
      ((actualFilling_holder_carrier_is_same_physical_C2_height T α α₀
        (fun i=>by rw [same i]; exact hq (j i)) x₀ (v t)).comp_contMDiffOn ((he m).of_le (by simp)))
  have read (t : ℝ) (Pt : (F.nativeSharp t).pressureAdmissible 0 (v t).val.1) (y : U) :
      actualFillingCenteredNativePressure A (F.nativeSharp t) 0 y.val
        ((v t).val.1∘(A.chart y.val).symm)=pressure (t,y) := by
    let R := (F.nativeSharp t).registerSameHeight 0 (v t).val.1 (wC₂ t) Pt
    have Y : y.val∈(A.chart (j i)).source := by
      rw [←same i]; exact y.property.1
    have Yc : A.chart (j i) y.val=(ι y).val := by rw [←same i] <;> rfl
    have g := R.writtenPressure_same_physical_point y.val (j i) y.val ⟨A.memSource y.val,Y⟩
    change R.writtenPressure y.val (A.chart y.val y.val)=_ at g
    have eq : R.slope (j i) (R.read (j i) (ι y).val)=b (t,y) := by
      funext k
      change chartDirectional (endUnitAxis k) ((v t).val.1∘(A.chart (j i)).symm)
        (actualAxisRepack (actualFillingNativeADMRead (j i) (ι y).val)).2=b (t,y) k
      let q : SpaceModel := (ι y).val
      have ax : (actualAxisRepack (actualFillingNativeADMRead (j i) q)).2=q := by
        simp only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
      have charts : ((A.chart (j i)).symm : SpaceModel→B)=((T.chart i).symm : SpaceModel→B) :=
        congrArg (fun h : OpenPartialHomeomorph B SpaceModel=>(h.symm : SpaceModel→B)) (same i).symm
      have read := (actualFilling_true_first_second_rows_of_same_normalized_holder_chart T α α₀ x₀
        (v t) i q y.property.2).1 k
      have col := congrArg₂
        (fun (h : SpaceModel→B) (z : SpaceModel)=>
          chartDirectional (endUnitAxis k) ((v t).val.1 ∘ h) z) charts ax
      exact col.trans (read.trans (bRead t y k).symm)
    have er : R.G (j i) (R.read (j i) (ι y).val)=G (w (t,y)) :=
      F.nativeSharpReadsAllOriginalMetricSlots t 0 (j i) (ι y).val
    let b₀ := R.read (j i) (ι y).val
    let a₀ := actualFillingTimeGraphConormal (R.slope (j i) b₀)
    have aEq : a₀=a (t,y) := congrArg actualFillingTimeGraphConormal eq
    have quad : R.writtenPressure (j i) (ι y).val= -(a₀ ⬝ᵥ ((R.G (j i) b₀)⁻¹ *ᵥ a₀)) :=
      actualFilling_true_pressure_same_full_conormal_quadratic (R.G (j i)) (R.slope (j i)) b₀
        (R.inverseSymmetric (j i) (ι y).val (hit y))
    have exactRead :
        -(a₀ ⬝ᵥ ((R.G (j i) b₀)⁻¹ *ᵥ a₀))=pressure (t,y) :=
      congrArg₂ (fun (c : Ix4→ℝ) (g : Matrix Ix4 Ix4 ℝ)=> -(c ⬝ᵥ (g⁻¹ *ᵥ c))) aEq er
    have coord := congrArg (R.writtenPressure (j i)) Yc
    change R.writtenPressure y.val (A.chart y.val y.val)=pressure (t,y)
    exact g.trans (coord.trans (quad.trans exactRead))
  have Pd : (F.nativeSharp s).pressureAdmissible 0 (v s).val.1 := P.self_of_nhds
  have Pos : 0<actualFillingCenteredNativePressure A (F.nativeSharp s) 0 x
      ((v s).val.1∘(A.chart x).symm) :=
    Pd x (A.chart x x) ((A.chart x).map_source (A.memSource x))
  have P0 : 0<pressure (s,z₀) := lt_of_lt_of_eq Pos (read s Pd z₀)
  let ℓ (p : ℝ×U) := L p.1 p.2.val
  let up (w : ℝ×U) : ℝ×B := (w.1,w.2.val)
  have upC : Continuous up := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have Lc' : ContinuousAt ℓ (s,z₀) :=
    ContinuousAt.comp_of_eq (g:=fun z : ℝ×B=>L z.1 z.2) (f:=up)
      (Lc x X) upC.continuousAt rfl
  let q (p : ℝ×U) := (1+ρ p.1)^4/4-(1-(ρ p.1)^2)*(ℓ p)^((2:ℝ)/3)/pressure p
  have qc : ContinuousAt q (s,z₀) := by
    change ContinuousAt (fun p : ℝ×U=>(1+ρ p.1)^4/4-(1-(ρ p.1)^2)*(ℓ p)^((2:ℝ)/3)/pressure p)
      (s,z₀)
    have d : ContinuousAt (fun p : ℝ×U=>ρ p.1) (s,z₀) := ρC.comp continuous_fst.continuousAt
    exact (((continuousAt_const.add d).pow 4).div_const 4).sub
      (((continuousAt_const.sub (d.pow 2)).mul
        (Lc'.rpow_const (Or.inl (Lp x X).ne'))).div Pc P0.ne')
  have reads (t : ℝ) (Pt : (F.nativeSharp t).pressureAdmissible 0 (v t).val.1) (y : U) :
      Q t y.val=q (t,y) := by
    exact (Qread t y.val).trans
      (congrArg (fun p : ℝ=>
        (1+ρ t)^4/4-(1-(ρ t)^2)*(L t y.val)^((2:ℝ)/3)/p) (read t Pt y))
  have Q0 : 0<Q s x := lt_of_lt_of_eq (base x X) (Qread s x).symm
  have q0 : 0<q (s,z₀) := lt_of_lt_of_eq Q0 (reads s Pd z₀)
  have E : {p : ℝ×U|0<q p}∈𝓝 (s,z₀) :=
    qc.eventually (Ioi_mem_nhds q0)
  rw [nhds_prod_eq] at E
  obtain ⟨U₁,h₁,U₂,h₂,inside⟩ := Filter.mem_prod_iff.mp E
  obtain ⟨V,VU,Vo,zV⟩ := mem_nhds_iff.mp h₂
  refine ⟨Subtype.val '' V,Uo.isOpenMap_subtype_val V Vo,⟨z₀,zV,rfl⟩,?_⟩
  filter_upwards [h₁,P] with t Tt Pt
  rintro y ⟨w,wt,rfl⟩
  rw [reads t Pt w]
  exact inside ⟨Tt,VU wt⟩

variable [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

/-- The local implicit branch on the same full Lorentz tensor
is smooth and preserves the strict original normalized gap.
Strictness is uniform over the actual compact comparison core,
using only physical pressure and the same coordinate slopes. -/
theorem c30rTod5_open_step_of_the_original_compact_positive_gap_family
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (F : C30RTod5ActualSameFillingSharpFamily A) (L : ℝ→B→ℝ)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (ρ : ℝ→ℝ) (s e : ℝ) (ρC : ContinuousAt ρ s) (ep : 0<e)
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
      (Ioo (s-e) (s+e)×ˢ(A.chart p).target))
    (Lor : ∀ t∈Ioo (s-e) (s+e),∀ p y,y∈(A.chart p).target→
      ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 (F.G t p y) a b=graphMinkowskiPair (J a) (J b))
    (x₀ : B) (u : B→ᵇℝ) (U : C30RTod5ActualNormalizedSharpZero F x₀ s u)
    (K : Set B) (Kc : IsCompact K)
    (Lc : ∀ x∈K,ContinuousAt (fun z : ℝ×B=>L z.1 z.2) (s,x))
    (Lp : ∀ x∈K,0<L s x)
    (base : ∀ x∈K,0<c30rTod5ReadParameterSharpContactGap F L ρ s u x) :
    ∀ᶠ t in 𝓝 s,∃ v,C30RTod5ActualNormalizedSharpZero F x₀ t v ∧
      ∀ x∈K,0<c30rTod5ReadParameterSharpContactGap F L ρ t v x := by
  classical
  obtain ⟨us,u₀,uP,uZ⟩ := U
  let α : ℝ := 1/2
  have α₀ : 0<α := by norm_num [α]
  have α₁ : α<1 := by norm_num [α]
  have sI : s∈Ioo (s-e) (s+e) := ⟨by linarith only [ep],by linarith only [ep]⟩
  have fullLor (t : ℝ) (tI : t∈Ioo (s-e) (s+e)) (p : B) (y : SpaceModel)
      (Y : y∈(A.chart p).target) :
      ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 ((F.nativeSharp t).metricAt 0 p (actualFillingNativeADMRead p y)) a b=
          graphMinkowskiPair (J a) (J b) := by
    rw [F.nativeSharpReadsAllOriginalMetricSlots]
    exact Lor t tI p y Y
  obtain ⟨N,T,v,charts,at_s,vC,eq⟩ :=
    actualFilling_one_smooth_original_horizontal_zero_owns_its_nearby_true_unprojected_Holder_zeros
      A F.nativeSharp he hq s e ep x₀ u us u₀ (F.nativeSharpKeepsTheSameJointPhysicalFamily _ joint)
      uP (fullLor s sI) uZ α α₀ α₁
  have tr (i : N) : ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (T.chart i) (T.chart i).source := by
    rw [charts i]
    exact hq i.val
  have nearP := eq.mono (fun _ h=>h.1)
  have nearGap :=
    c30rTod5_the_same_Holder_branch_preserves_its_true_strict_comparison_on_the_whole_compact_core
      A F L T Subtype.val charts α α₀ x₀ ρ s ρC v vC he hq _ isOpen_Ioo sI joint nearP K Kc Lc Lp
      (fun x X=>by rw [at_s]; exact base x X)
  filter_upwards [eq,nearGap,isOpen_Ioo.mem_nhds sI] with t E Gap J
  have t₂ : ContMDiff CutModel RModel 2 ((v t).val.1:B→ℝ) :=
    actualFilling_holder_carrier_is_same_physical_C2_height T α α₀ tr x₀ (v t)
  have written (p : B) : ContDiffOn ℝ 2 (((v t).val.1:B→ℝ)∘(A.chart p).symm) (A.chart p).target :=
    contMDiffOn_iff_contDiffOn.mp (t₂.comp_contMDiffOn ((he p).of_le (by simp)))
  let D := F.nativeSharp t
  let W := D.registerSameHeight 0 (v t).val.1 written E.1
  have Wzero : W.residual=0 :=
    (c30rLead14_registered_maximal_residual_is_the_same_real_compact_ADM_residual
      A D W 0 (v t).val.1 rfl rfl rfl).trans E.2
  have smooth : ContMDiff CutModel RModel ∞ ((v t).val.1:B→ℝ) :=
    actualFilling_the_same_original_compact_ADM_Holder_zero_is_smooth_by_its_own_physical_flux
      A D hq T Subtype.val charts α α₀ α₁ x₀ (v t) 0 E.1 written Wzero (fullLor t J)
  exact ⟨(v t).val.1,⟨smooth,(actualFilling_holder_domain_same_physical_reads T α x₀ (v t)).1,E.1,E.2⟩,Gap⟩

#print axioms c30rTod5_the_same_Holder_branch_preserves_its_true_strict_comparison_on_the_whole_compact_core
#print axioms c30rTod5_open_step_of_the_original_compact_positive_gap_family
end
end EMClassification.Tod4
