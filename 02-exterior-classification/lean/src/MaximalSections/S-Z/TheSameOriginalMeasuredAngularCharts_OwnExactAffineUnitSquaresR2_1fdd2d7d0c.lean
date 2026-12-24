import TOD4_DEGENERATE_END_ACTUAL_NH_SCREEN_SMOOTH_PARTITION
import C30RTod5EachTrueAngularChartHasOneActualAffineUnitSquareInItsOwnGenuineImage

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

local notation "P₂" => ℝ×ℝ
local notation "PModel" => 𝓘(ℝ,ℝ×ℝ)

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (ℝ×ℝ) B]
  [IsManifold PModel ((⊤ : ENat) : WithTop ENat) B]

private theorem c30rTod5_product_screen_smooth_compact_bump
    [T2Space B] [SecondCountableTopology B] (O : Set B) (o : IsOpen O) (x : B) (hx : x∈O) :
    ∃ b : B→ℝ,ContMDiff PModel 𝓘(ℝ) ∞ b ∧ HasCompactSupport b ∧
      tsupport b⊆O ∧ (∀ᶠ y in 𝓝 x,b y=1) ∧ ∀ y,b y∈Icc (0:ℝ) 1 := by
  let _ : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace (ℝ×ℝ) B
  obtain ⟨K,kC,kx,kO⟩ := exists_compact_subset o hx
  obtain ⟨b,b1,b0,bI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior PModel
    (n:=(⊤ : ENat)) (isClosed_singleton (x:=x)) (singleton_subset_iff.mpr kx)
  have P : support (b:B→ℝ)⊆K := fun y hy=>by
    by_contra n
    exact hy (b0 y n)
  have T : tsupport (b:B→ℝ)⊆K := closure_minimal P kC.isClosed
  refine ⟨b,b.contMDiff,kC.of_isClosed_subset isClosed_closure T,T.trans kO,?_,bI⟩
  simpa using b1

omit [IsManifold PModel ((⊤ : ENat) : WithTop ENat) B] in
private theorem c30rTod5_product_screen_partition_from_smooth_bumps {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (b : ι→B→ℝ)
    (hb : ∀ i,ContMDiff PModel 𝓘(ℝ) ∞ (b i) ∧ HasCompactSupport (b i) ∧
      ∀ x,b i x∈Icc (0:ℝ) 1) :
    ∃ w : ι→B→ℝ,
      (∀ i∈s,ContMDiff PModel 𝓘(ℝ) ∞ (w i) ∧ HasCompactSupport (w i) ∧
        tsupport (w i)⊆tsupport (b i) ∧ ∀ x,0≤w i x) ∧
      ∀ x,(∑ i∈s,w i x)=1-∏ i∈s,(1-b i x) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _=>0,?_,?_⟩
    · simp
    · simp
  | @insert i s hi ih =>
    obtain ⟨w,hw,hs⟩ := ih
    let W := fun j x=>if j=i then b i x else (1-b i x)*w j x
    have wi : W i=b i := by funext x; simp [W]
    have wj (j : ι) (ne : j≠i) : W j=fun x=>(1-b i x)*w j x := by
      funext x
      simp only [W,ite_eq_right ne]
    refine ⟨W,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [wi]
        exact ⟨(hb j).1,(hb j).2.1,Subset.rfl,fun x=>((hb j).2.2 x).1⟩
      · have n : j≠i := fun e=>hi (e▸hj)
        have H := hw j hj
        have K : tsupport (W j)⊆tsupport (w j) := by
          apply closure_mono
          intro x hx hzero
          apply hx
          change w j x=0 at hzero
          rw [wj j n,mul_eq_zero]
          exact Or.inr hzero
        refine ⟨?_,H.2.1.of_isClosed_subset isClosed_closure K,K.trans H.2.2.1,?_⟩
        · rw [wj j n]
          exact (contMDiff_const.sub (hb i).1).mul H.1
        · intro x
          rw [wj j n]
          exact mul_nonneg (sub_nonneg.mpr ((hb i).2.2 x).2) (H.2.2.2 x)
    · intro x
      rw [Finset.sum_insert hi,Finset.prod_insert hi,wi]
      have E : (∑ j∈s,W j x)=(1-b i x)*∑ j∈s,w j x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j hj=>congrFun (wj j (fun e=>hi (e▸hj))) x)
      rw [E,hs]
      ring

private theorem c30rTod5_product_screen_finite_smooth_partition
    [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    (O : B→Set B) (o : ∀ x,IsOpen (O x)) (h : ∀ x,x∈O x) :
    ∃ w : B→B→ℝ,∃ N : Finset B,
      (∀ y∈N,ContMDiff PModel 𝓘(ℝ) ∞ (w y) ∧ HasCompactSupport (w y) ∧
        tsupport (w y)⊆O y ∧ ∀ x,0≤w y x) ∧ ∀ x,∑ y∈N,w y x=1 := by
  classical
  choose b bS bK bO bU bI using fun y=>c30rTod5_product_screen_smooth_compact_bump (O y) (o y) y (h y)
  let U := fun y=>interior {x|b y x=1}
  have hu (y : B) : y∈U y := mem_interior_iff_mem_nhds.mpr (bU y)
  obtain ⟨N,n⟩ := isCompact_univ.elim_finite_subcover U (fun _=>isOpen_interior)
    (fun y _=>mem_iUnion.mpr ⟨y,hu y⟩)
  obtain ⟨w,ww,E⟩ := c30rTod5_product_screen_partition_from_smooth_bumps N b (fun y=>⟨bS y,bK y,bI y⟩)
  refine ⟨w,N,fun y hy=>⟨(ww y hy).1,(ww y hy).2.1,(ww y hy).2.2.1.trans (bO y),(ww y hy).2.2.2⟩,?_⟩
  intro x
  obtain ⟨y,Y⟩ := mem_iUnion.mp (n (mem_univ x))
  obtain ⟨yN,yU⟩ := mem_iUnion.mp Y
  have z := (show x∈{q : B | b y q=1} from interior_subset yU)
  rw [E,Finset.prod_eq_zero yN (by rw [z,sub_self]),sub_zero]


/-- Choose one finite partition directly on the original angular points.
Each supports one physical square in its previously marked smooth
coordinate room, with the exact affine reader retained. This is a
construction of the carrier needed by Rellich, not a supplied Sobolev
partition or a separate coordinate sphere. -/
theorem c30rTod5_each_given_original_two_way_native_angular_room_can_be_used_for_the_whole_finite_smooth_partition_after_one_affine_writing
    [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    (p:B→OpenPartialHomeomorph B P₂) (sp:∀y,y∈(p y).source)
    (forward:∀y,ContMDiffOn PModel PModel ∞ (p y) (p y).source)
    (inverse:∀y,ContMDiffOn PModel PModel ∞ (p y).symm (p y).target) :
    ∃ (e : B→OpenPartialHomeomorph B P₂) (a : B→ℝ)
      (χ : B→B→ℝ) (N : Finset B),
    (∀ i,0<a i ∧ (e i).source=(p i).source ∧
      e i i=((1/2:ℝ),(1/2:ℝ)) ∧ (Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1)⊆(e i).target ∧
      (∀ y:B,p i y=p i i+a i • (e i y-((1/2:ℝ),(1/2:ℝ)))) ∧
      (∀ z:P₂,(e i).symm z=(p i).symm (p i i+a i • (z-((1/2:ℝ),(1/2:ℝ))))) ∧
      ContMDiffOn PModel PModel ∞ (e i) (e i).source ∧
      ContMDiffOn PModel PModel ∞ (e i).symm (e i).target) ∧
    (∀ i∈N,ContMDiff PModel 𝓘(ℝ) ∞ (χ i) ∧ HasCompactSupport (χ i) ∧
      tsupport (χ i)⊆(e i).source ∧ (e i) '' tsupport (χ i)⊆Ioo (0:ℝ) 1×ˢIoo (0:ℝ) 1 ∧
      ∀ x,χ i x∈Icc (0:ℝ) 1) ∧
    ∀ x,∑i∈N,χ i x=1 := by
  classical
  have all (i:B) := c30rTod5_every_actual_smooth_angular_room_contains_its_own_closed_unit_square_after_only_a_true_affine_rewriting
    (p i) i (sp i) (forward i) (inverse i)
  choose e a ap es ec et ef eb em en using all
  let V : Set P₂:=Ioo (0:ℝ) 1×ˢIoo (0:ℝ) 1
  have Vo : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  let O (i:B) : Set B := (e i).source∩(e i) ⁻¹' V
  have inside(i:B):i∈O i:=by
    refine ⟨(es i).symm ▸ sp i,?_⟩
    change e i i∈V
    rw [ec i]
    exact ⟨⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩⟩
  have Oo(i:B):IsOpen (O i):=by
    rw [isOpen_iff_mem_nhds]
    intro x X
    have co : ContinuousAt (e i) x :=
      (e i).continuousOn.continuousAt ((e i).open_source.mem_nhds X.1)
    exact Filter.inter_mem ((e i).open_source.mem_nhds X.1) (co.preimage_mem_nhds (Vo.mem_nhds X.2))
  obtain ⟨χ,N,χM,one⟩:=c30rTod5_product_screen_finite_smooth_partition O Oo inside
  refine ⟨e,a,χ,N,fun i=>⟨ap i,es i,ec i,et i,ef i,eb i,em i,en i⟩,?_,one⟩
  intro i I
  obtain ⟨sm,k,supp,pos⟩:=χM i I
  refine ⟨sm,k,supp.trans inter_subset_left,?_,?_⟩
  · rintro z ⟨x,X,rfl⟩
    exact (supp X).2
  · intro x
    refine ⟨pos x,?_⟩
    rw [←one x]
    exact Finset.single_le_sum (fun j J=>(χM j J).2.2.2 x) I

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_given_original_two_way_native_angular_room_can_be_used_for_the_whole_finite_smooth_partition_after_one_affine_writing