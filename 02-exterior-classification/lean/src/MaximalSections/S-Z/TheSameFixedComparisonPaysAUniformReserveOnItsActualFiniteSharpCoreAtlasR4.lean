import C30RTod5OneFixedActualSharpComparisonGraphPaysTheEntireCompactTiltReserveR2
import C30RTod5TheActualFixedComparisonHeightHasOneContinuousPhysicalAngleR3

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B]

/-- A finite supply of true compact chart tubes uses one reserve for
the genuine fixed comparison clock. Neither the holes occupied by
caps nor an old time condition on the sharp metric are covered by
this reserve. The same function is allowed different coordinate
expressions on the different physical rooms. -/
theorem c30rTod5_finitely_many_true_sharp_rooms_have_one_original_fixed_comparison_reserve
    {I : Type*} [Fintype I] (G : I→ℝ→Cov2) (σ : I→SpaceTimeModel→ℝ)
    (U K : I→Set (ℝ×SpaceTimeModel))
    (Uo : ∀ i,IsOpen (U i)) (Kc : ∀ i,IsCompact (K i)) (KU : ∀ i,K i⊆U i)
    (GS : ∀ i a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G i z.1 z.2 a b) (U i))
    (det : ∀ i z,z∈U i→IsUnit (G i z.1 z.2).det)
    (σS : ∀ i,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>σ i z.2) (U i))
    (T : ∀ i z,z∈U i→0<graphActualClockSquare (G i z.1) (σ i) z.2) :
    ∃ a b c L : ℝ,0≤a∧0≤b∧0≤c∧0<L ∧
      ∀ i z,z∈K i→C30RLead14OriginalWeightedReserve (G i z.1) (σ i) z.2 a b c L := by
  classical
  choose a b c l a0 b0 c0 l0 R using
    (fun i=>c30rTod5_one_fixed_actual_temporal_clock_pays_all_original_ambient_jets_on_each_compact_sharp_room
      (G i) (σ i) (U i) (K i) (Uo i) (Kc i) (KU i) (GS i) (det i) (σS i) (T i))
  let A := ∑ i : I,a i
  let B₀ := ∑ i : I,b i
  let C := ∑ i : I,c i
  let D := 1+∑ i : I,(l i)⁻¹
  have D0 : 0<D := by
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg (fun i _=>inv_nonneg.mpr (l0 i).le))
  refine ⟨A,B₀,C,D⁻¹,Finset.sum_nonneg (fun i _=>a0 i),Finset.sum_nonneg (fun i _=>b0 i),
    Finset.sum_nonneg (fun i _=>c0 i),inv_pos.mpr D0,?_⟩
  intro i z Z
  have aa : a i≤A := Finset.single_le_sum (fun k _=>a0 k) (Finset.mem_univ i)
  have bb : b i≤B₀ := Finset.single_le_sum (fun k _=>b0 k) (Finset.mem_univ i)
  have cc : c i≤C := Finset.single_le_sum (fun k _=>c0 k) (Finset.mem_univ i)
  have p : (l i)⁻¹≤D := (Finset.single_le_sum (fun k _=>inv_nonneg.mpr (l0 k).le)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have dl : D⁻¹≤l i := by
    have e := (inv_le_inv₀ D0 (inv_pos.mpr (l0 i))).mpr p
    simpa only [inv_inv] using e
  let h := R i z Z
  exact ⟨(a0 i).trans aa,(b0 i).trans bb,(c0 i).trans cc,inv_pos.mpr D0,dl.trans h.hL,
    fun i j=>(h.gVal i j).trans aa,fun i j=>(h.invVal i j).trans bb,
    fun i j k=>(h.gFirst i j k).trans aa,fun i j k m=>(h.gSecond i j k m).trans aa,
    fun i=>(h.clockVal i).trans cc,fun i j=>(h.clockFirst i j).trans cc,
    fun i j k=>(h.clockSecond i j k).trans cc⟩

/-- The real compact orbit set chooses finitely many of its own
retained buffered charts. For every true event over it, the reserve
belongs to the chart metric of that same sharp family, this fixed
comparison height and the full height interval. The chosen graph
being estimated never enters the constants. -/
theorem c30rTod5_the_actual_compact_true_block_and_one_fixed_sharp_clock_pay_all_its_native_weight_rooms
    (A : ActualSpatialMetricAtlas B) (G : ℝ→B→Cov2) (u₀ : B→ℝ) (c lo hi : ℝ)
    (J : Set ℝ) (Jc : IsCompact J) (K : Set B) (Kc : IsCompact K)
    (V : Set B) (Vo : IsOpen V) (KV : K⊆V)
    (U : B→Set (ℝ×SpaceTimeModel)) (Uo : ∀ p,IsOpen (U p))
    (contains : ∀ p s y,s∈J→y∈(A.chart p).target→(A.chart p).symm y∈V→
      ∀ t∈Icc lo hi,(s,actualAxisRepack.symm (t,y))∈U p)
    (chart : ∀ p z,z∈U p→(actualAxisRepack z.2).2∈(A.chart p).target)
    (GS : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 p z.2 a b) (U p))
    (det : ∀ p z,z∈U p→IsUnit (G z.1 p z.2).det)
    (uc : ∀ p,ContDiffOn ℝ ∞ (u₀∘(A.chart p).symm) (A.chart p).target)
    (T : ∀ p z,z∈U p→
      0<graphActualClockSquare (G z.1 p) (c30rTod5TrueComparisonClock (u₀∘(A.chart p).symm) c) z.2) :
    ∃ a b C L : ℝ,0≤a∧0≤b∧0≤C∧0<L ∧ ∀ x∈K,∃ p,
      x∈(A.chart p).source∧∀ s∈J,∀ t∈Icc lo hi,
        C30RLead14OriginalWeightedReserve (G s p)
          (c30rTod5TrueComparisonClock (u₀∘(A.chart p).symm) c)
          (actualAxisRepack.symm (t,A.chart p x)) a b C L := by
  classical
  let O (p : B) := (A.chart p).target∩(A.chart p).symm ⁻¹' V
  have OO (p : B) : IsOpen (O p) :=
    (A.chart p).continuousOn_symm.isOpen_inter_preimage (A.chart p).open_target Vo
  have there (p : K) : (A.chart p.val) p.val∈O p.val := by
    refine ⟨(A.chart p.val).map_source (A.memSource p.val),?_⟩
    change (A.chart p.val).symm ((A.chart p.val) p.val)∈V
    rw [(A.chart p.val).left_inv (A.memSource p.val)]
    exact KV p.property
  have radii (p : K) : ∃ r>0,ball ((A.chart p.val) p.val) r⊆O p.val :=
    Metric.mem_nhds_iff.mp ((OO p.val).mem_nhds (there p))
  choose r rP rO using radii
  let W (p : K) := (A.chart p.val).source∩(A.chart p.val) ⁻¹' ball ((A.chart p.val) p.val) (r p/2)
  have WO (p : K) : IsOpen (W p) :=
    (A.chart p.val).continuousOn.isOpen_inter_preimage (A.chart p.val).open_source isOpen_ball
  have all : K⊆⋃ i : K,W i := by
    intro x X
    exact mem_iUnion.mpr ⟨⟨x,X⟩,A.memSource x,mem_ball_self (half_pos (rP ⟨x,X⟩))⟩
  obtain ⟨N,NC⟩ := Kc.elim_finite_subcover W WO all
  let root (i : N) : B := i.val.val
  let center (p : B) : SpaceModel := A.chart p p
  let E (i : N) : Set SpaceModel := closedBall (center (root i)) (r i.val/2)
  have EC (i : N) : IsCompact (E i) := isCompact_closedBall _ _
  have EO (i : N) : E i⊆O (root i) := by
    have h : r i.val/2<r i.val := half_lt_self (rP i.val)
    have B : E i⊆ball (center (root i)) (r i.val) := closedBall_subset_ball h
    exact B.trans (rO i.val)
  let KEvent (i : N) : Set (ℝ×SpaceTimeModel) :=
    J×ˢ(actualAxisRepack.symm '' (Icc lo hi×ˢE i))
  have KECompact (i : N) : IsCompact (KEvent i) := by
    have A₀ : IsCompact (Icc lo hi×ˢE i) := isCompact_Icc.prod (EC i)
    have B₀ : IsCompact (actualAxisRepack.symm '' (Icc lo hi×ˢE i)) :=
      A₀.image actualAxisRepack.symm.continuous
    exact Jc.prod B₀
  have KESub (i : N) : KEvent i⊆U (root i) := by
    rintro ⟨s,z⟩ ⟨S,⟨⟨h,y⟩,⟨H,Y⟩,rfl⟩⟩
    have hy : y∈O (root i) := EO i Y
    exact contains (root i) s y S hy.1 hy.2 h H
  let g : N→ℝ→Cov2 := fun i s=>G s (root i)
  let UU : N→Set (ℝ×SpaceTimeModel) := fun i=>U (root i)
  let σ (i : N) := c30rTod5TrueComparisonClock (u₀∘(A.chart (root i)).symm) c
  let Z : (ℝ×SpaceTimeModel)→L[ℝ]SpaceTimeModel := ContinuousLinearMap.snd ℝ ℝ SpaceTimeModel
  let X : (ℝ×SpaceTimeModel)→L[ℝ]SpaceModel :=
    (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp (actualAxisRepack.toContinuousLinearMap.comp Z)
  have Zs : ContDiff ℝ ∞ (fun z : ℝ×SpaceTimeModel=>axisRead 0 (Z z)) :=
    (axisRead 0).contDiff.comp Z.contDiff
  have σs (i : N) : ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>σ i z.2) (UU i) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>
      axisRead 0 (Z z)-(u₀∘(A.chart (root i)).symm) (X z)+c) (UU i)
    have sc : ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>
        (u₀∘(A.chart (root i)).symm) (X z)) (UU i) :=
      (uc (root i)).comp X.contDiff.contDiffOn (fun z Z₀=>chart (root i) z Z₀)
    exact (Zs.contDiffOn.sub sc).add contDiffOn_const
  have gl (i : N) (a b : Ix4) :
      ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>g i z.1 z.2 a b) (UU i) := GS (root i) a b
  have nd (i : N) (z : ℝ×SpaceTimeModel) (H : z∈UU i) : IsUnit (g i z.1 z.2).det :=
    det (root i) z H
  have te (i : N) (z : ℝ×SpaceTimeModel) (H : z∈UU i) :
      0<graphActualClockSquare (g i z.1) (σ i) z.2 := T (root i) z H
  obtain ⟨a,b,k,L,a0,b0,k0,L0,price⟩ :=
    c30rTod5_finitely_many_true_sharp_rooms_have_one_original_fixed_comparison_reserve
      (I:=N) g σ UU KEvent (fun i=>Uo (root i)) KECompact KESub gl nd σs te
  refine ⟨a,b,k,L,a0,b0,k0,L0,?_⟩
  intro x xK
  obtain ⟨p,mp⟩ := mem_iUnion.mp (NC xK)
  obtain ⟨hp,hx⟩ := mem_iUnion.mp mp
  let i : N := ⟨p,hp⟩
  have hxW : x∈W p := hx
  refine ⟨p.val,hxW.1,?_⟩
  intro s S h H
  have xE : A.chart p.val x∈E i := ball_subset_closedBall hxW.2
  exact price i (s,actualAxisRepack.symm (h,A.chart p.val x))
    ⟨S,⟨(h,A.chart p.val x),⟨H,xE⟩,rfl⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_finitely_many_true_sharp_rooms_have_one_original_fixed_comparison_reserve
#print axioms EMClassification.Tod4.c30rTod5_the_actual_compact_true_block_and_one_fixed_sharp_clock_pay_all_its_native_weight_rooms
