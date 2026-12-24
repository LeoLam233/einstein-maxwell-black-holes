import TOD4_GLOBAL_PRIMITIVE_GERMS_R3
import Mathlib.Topology.Germ
import Mathlib.Topology.Connected.Clopen

/-! The cooriented original cut determines a locally constant jump
cocycle, with jump one. The same original simply connected exterior
kills its monodromy. This proves the actual two-sided open separation
without first assuming any spacelike replacement section. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

structure ActualS1OriginalCoorientedCutCharts (M : Type*) [TopologicalSpace M]
    (S : Set M) where
  U : M→Set M
  op : ∀ i,IsOpen (U i)
  mem : ∀ i,i∈U i
  d : M→M→ℝ
  dc : ∀ i,ContinuousOn (d i) (U i)
  cut : ∀ i x,x∈U i→(x∈S↔d i x=0)
  cooriented : ∀ i j x,x∈U i∩U j→x∈S→
    ∀ᶠ y in 𝓝 x,(0<d i y↔0<d j y)

def actualS1OriginalSideStep (t : ℝ) : ℝ :=
  if 0<t then 1 else 0

theorem ActualS1OriginalCoorientedCutCharts.step_constant_off_cut
    {M : Type*} [TopologicalSpace M] {S : Set M}
    (A : ActualS1OriginalCoorientedCutCharts M S) (i x : M) (X : x∈A.U i) (N : x∉S) :
    (fun y=>actualS1OriginalSideStep (A.d i y)) =ᶠ[𝓝 x]
      fun _=>actualS1OriginalSideStep (A.d i x) := by
  have D := (A.dc i x X).continuousAt ((A.op i).mem_nhds X)
  have n : A.d i x≠0 := fun h=>N ((A.cut i x X).mpr h)
  rcases lt_or_gt_of_ne n with h|h
  · filter_upwards [D.tendsto.eventually (Iio_mem_nhds h)] with y Y
    exact (ite_eq_right (not_lt_of_ge Y.le)).trans (ite_eq_right (not_lt_of_ge h.le)).symm
  · filter_upwards [D.tendsto.eventually (Ioi_mem_nhds h)] with y Y
    exact (ite_eq_left Y).trans (ite_eq_left h).symm

theorem ActualS1OriginalCoorientedCutCharts.original_jump_has_one_global_side_index
    {M : Type*} [TopologicalSpace M] [LocallyPathConnectedSpace M]
    [SimplyConnectedSpace M] {S : Set M}
    (A : ActualS1OriginalCoorientedCutCharts M S) (b : S) :
    ∃ f : M→ℝ, ∀ i x, x∈A.U i→
      f =ᶠ[𝓝 x] fun y=>f x +
        (actualS1OriginalSideStep (A.d i y)-actualS1OriginalSideStep (A.d i x)) := by
  let K : LocalPrimitiveCover M :=
    { U := A.U
      open_U := A.op
      mem_U := A.mem
      p := fun i y=>actualS1OriginalSideStep (A.d i y)
      transition := by
        intro i j x X
        by_cases XS : x∈S
        · have cI := (A.cut i x X.1).mp XS
          have cJ := (A.cut j x X.2).mp XS
          filter_upwards [A.cooriented i j x X XS] with y Y
          rw [cI,cJ,sub_self]
          unfold actualS1OriginalSideStep
          by_cases Q : 0<A.d i y
          · rw [ite_eq_left Q,ite_eq_left (Y.mp Q),sub_self]
          · rw [ite_eq_right Q,ite_eq_right (fun H=>Q (Y.mpr H)),sub_self]
        · filter_upwards [A.step_constant_off_cut i x X.1 XS,
            A.step_constant_off_cut j x X.2 XS] with y Y Z
          exact congrArg₂ Sub.sub Y Z }
  obtain ⟨f,F⟩ := K.global_germs b.val
  refine ⟨f,fun i x X=>?_⟩
  obtain ⟨c,C⟩ := F i x X
  have V : f x=actualS1OriginalSideStep (A.d i x)+c := C.eq_of_nhds
  filter_upwards [C] with y Y
  change f y=actualS1OriginalSideStep (A.d i y)+c at Y
  rw [Y,V]
  ring

theorem ActualS1OriginalCoorientedCutCharts.original_cut_has_two_actual_open_sides
    {M : Type*} [TopologicalSpace M] [LocallyPathConnectedSpace M]
    [SimplyConnectedSpace M] {S : Set M} [PreconnectedSpace S]
    (A : ActualS1OriginalCoorientedCutCharts M S) (closed : IsClosed S) (b : S) :
    ∃ P F : Set M,IsOpen P ∧ IsOpen F ∧ Disjoint P F ∧ Disjoint P S ∧
      Disjoint F S ∧ P∪F∪S=univ ∧
      ∀ i x,x∈A.U i→x∈S→∀ᶠ y in 𝓝 x,
        ((y∈P↔A.d i y<0) ∧ (y∈F↔0<A.d i y)) := by
  obtain ⟨f,R⟩ := A.original_jump_has_one_global_side_index b
  let c := f b.val
  let P := {x : M | x∉S ∧ f x=c}
  let F := {x : M | x∉S ∧ f x=c+1}
  have localS (i x : M) (X : x∈A.U i) (H : x∈S) :
      f =ᶠ[𝓝 x] fun y=>f x+actualS1OriginalSideStep (A.d i y) := by
    have E : A.d i x=0 := (A.cut i x X).mp H
    have Q : actualS1OriginalSideStep (A.d i x)=0 := by simp [actualS1OriginalSideStep,E]
    simpa only [Q,sub_zero] using R i x X
  have ofs (x : M) (H : x∉S) : f =ᶠ[𝓝 x] fun _=>f x := by
    filter_upwards [R x x (A.mem x),A.step_constant_off_cut x x (A.mem x) H] with y Y E
    rw [Y,E,sub_self,add_zero]
  have constS : ∀ t∈S,f t=c := by
    intro t T
    let r : S→ℝ := fun u=>f u.val
    have G (x : S) : ((r : S→ℝ) : Filter.Germ (𝓝 x) ℝ).IsConstant := by
      change ∃ a : ℝ,r=ᶠ[𝓝 x] fun _=>a
      refine ⟨r x,?_⟩
      have path : ContinuousAt (fun y:S=>y.val) x := continuous_subtype_val.continuousAt
      have E := (localS x.val x.val (A.mem x.val) x.property).comp_tendsto path
      have U := path.tendsto.eventually ((A.op x.val).eventually_mem (A.mem x.val))
      filter_upwards [E,U] with y Y H
      change y.val∈A.U x.val at H
      change f y.val=f x.val+actualS1OriginalSideStep (A.d x.val y.val) at Y
      have Z := (A.cut x.val y.val H).mp y.property
      have Q : actualS1OriginalSideStep (A.d x.val y.val)=0 := by simp [actualS1OriginalSideStep,Z]
      change f y.val=f x.val
      rwa [Q,add_zero] at Y
    exact eq_of_germ_isConstant G (⟨t,T⟩:S) b
  let C := {t : M | f t=c∨f t=c+1}
  have nearC (x : M) (X : x∈S) : ∀ᶠ y in 𝓝 x,y∈C := by
    filter_upwards [localS x x (A.mem x) X] with y Y
    rw [constS x X] at Y
    by_cases H : 0<A.d x y
    · exact Or.inr (by simpa only [actualS1OriginalSideStep,ite_eq_left H] using Y)
    · exact Or.inl (by simpa only [actualS1OriginalSideStep,ite_eq_right H,add_zero] using Y)
  have Co : IsOpen C := by
    rw [isOpen_iff_mem_nhds]
    intro x X
    by_cases H : x∈S
    · exact nearC x H
    · filter_upwards [ofs x H] with y Y
      change f y=c∨f y=c+1
      rw [Y]
      exact X
  have Cco : IsOpen Cᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro x X
    have H : x∉S := fun h=>X ((nearC x h).self_of_nhds)
    filter_upwards [ofs x H] with y Y
    change ¬(f y=c∨f y=c+1)
    rw [Y]
    exact X
  have CU : C=univ := by
    rcases isClopen_iff.mp (show IsClopen C from ⟨isOpen_compl_iff.mp Cco,Co⟩) with E|E
    · have V : b.val∈C := (nearC b.val b.property).self_of_nhds
      rw [E] at V
      exact V.elim
    · exact E
  have ofiber (k : ℝ) : IsOpen {x : M | x∉S ∧ f x=k} := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨X,H⟩
    filter_upwards [closed.isOpen_compl.eventually_mem X,ofs x X] with y Y E
    exact ⟨Y,E.trans H⟩
  refine ⟨P,F,ofiber c,ofiber (c+1),?_,?_,?_,?_,?_⟩
  · rw [Set.disjoint_left]
    rintro x ⟨_,E⟩ ⟨_,H⟩
    linarith only [E,H]
  · exact Set.disjoint_left.mpr (fun _ X Y=>X.1 Y)
  · exact Set.disjoint_left.mpr (fun _ X Y=>X.1 Y)
  · ext x
    constructor
    · exact fun _=>mem_univ x
    · intro _
      by_cases H : x∈S
      · exact Or.inr H
      · have D : x∈C := CU.symm ▸ mem_univ x
        exact Or.inl (D.imp (fun E=>⟨H,E⟩) (fun E=>⟨H,E⟩))
  · intro i x X H
    filter_upwards [localS i x X H,(A.op i).eventually_mem X] with y Y U
    have Z := A.cut i y U
    rw [constS x H] at Y
    change (y∉S ∧ f y=c↔A.d i y<0) ∧ (y∉S ∧ f y=c+1↔0<A.d i y)
    rcases lt_trichotomy (A.d i y) 0 with L|E|R'
    · have P₀ := (Z.not.mpr L.ne)
      have f₀ : f y=c := by simpa only [actualS1OriginalSideStep,ite_eq_right (not_lt_of_ge L.le),add_zero] using Y
      refine ⟨⟨fun _=>L,fun _=>⟨P₀,f₀⟩⟩,⟨?_,?_⟩⟩
      · intro E
        linarith only [E.2,f₀]
      · intro E
        exact (L.not_ge E.le).elim
    · have S₀ := Z.mpr E
      simp [S₀,E]
    · have P₀ := (Z.not.mpr R'.ne')
      have f₁ : f y=c+1 := by simpa only [actualS1OriginalSideStep,ite_eq_left R'] using Y
      refine ⟨⟨?_,?_⟩,⟨fun _=>R',fun _=>⟨P₀,f₁⟩⟩⟩
      · intro E
        linarith only [E.2,f₁]
      · intro E
        exact (R'.not_ge E.le).elim

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.ActualS1OriginalCoorientedCutCharts.step_constant_off_cut
#print axioms EMClassification.Tod4.ActualS1OriginalCoorientedCutCharts.original_jump_has_one_global_side_index
#print axioms EMClassification.Tod4.ActualS1OriginalCoorientedCutCharts.original_cut_has_two_actual_open_sides
